/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Circuit.Execution
public import Masking.Security.Relations
public import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Multiplication gadgets

## Main definitions

* `Masking.iswMul n k`: the multiplication of Ishai, Sahai and Wagner on `k`-bit words with `n`
  shares. The operation is bitwise AND, or `k` parallel Boolean products. The cost is
  `n ^ 2` word ANDs, `2 * n * (n - 1)` word XORs and `n * (n - 1) / 2` fresh words.
  Build, size and correctness hold for every `n` and `k`. SNI has order `n - 1`,
  which is zero at zero and one shares.
* `Masking.domAnd`: the first-order AND gadget with domain-oriented masking on bits.
  It uses two shares, four AND gates, four XOR gates and one fresh bit. It satisfies
  SNI and probing security at order one. The model counts gates and omits registers
  and glitch behaviour.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* G. Barthe et al., *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
* H. Groß, S. Mangard, T. Korak, *Domain-Oriented Masking*, TIS 2016.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The ISW multiplication -/

section ISW

variable {k inputCount : ℕ}

/-- The pairs `(i, j)` with `i < j < n`, in the sequence of the algorithm. -/
def iswPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i, j)

/-- For each pair `(i, j)` with `i < j`: a new random value `r i j`, and the value
`r j i = (r i j ⊕ a i ∧ b j) ⊕ a j ∧ b i`. The result is the table of these wires. -/
def iswPairsM (base : ℕ) (as bs : List WireId) :
    List (ℕ × ℕ) → BuildM (wordSignature k) inputCount (List ((ℕ × ℕ) × WireId))
  | [] => pure []
  | (i, j) :: rest => do
      let ai ← getWire as i
      let aj ← getWire as j
      let bi ← getWire bs i
      let bj ← getWire bs j
      let r ← freshRand base
      let t ← Word.and ai bj
      let u ← Word.xor r t
      let v ← Word.and aj bi
      let w ← Word.xor u v
      let tail ← iswPairsM base as bs rest
      pure (((i, j), r) :: ((j, i), w) :: tail)

/-- The ISW multiplication of two lists of share wires. -/
def iswMulM (base : ℕ) (as bs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let n := as.length
  let table ← iswPairsM base as bs (iswPairs n)
  (List.range n).mapM fun i => do
    let ai ← getWire as i
    let bi ← getWire bs i
    let c ← Word.and ai bi
    let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
    rs.foldlM (fun c r => Word.xor c r) c

end ISW

/-- The program of the ISW multiplication. -/
def iswMulBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let cs ← iswMulM (randId 2 n 0) (shareIds n 0) (shareIds n 1)
  pure [cs]

/-- The ISW multiplication with `n` shares on `k`-bit words. -/
def iswMul (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (n * (n - 1) / 2) (iswMulBody n k)

namespace ISW

open Word

variable {k n r : ℕ}

theorem mem_pairs {i j : ℕ} : (i, j) ∈ iswPairs n ↔ i < j ∧ j < n := by
  simp [iswPairs]
  omega

theorem pairs_succ (n : ℕ) : (iswPairs (n + 1)).length = (iswPairs n).length + n := by
  let row (m i : ℕ) := ((List.range m).filter (i < ·)).map fun j => (i, j)
  have grow (l : List ℕ) (h : ∀ i ∈ l, i < n) :
      (l.flatMap (row (n+1))).length = (l.flatMap (row n)).length + l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := h i (by simp)
      have e : row (n + 1) i = row n i ++ [(i,n)] := by
        simp [row, List.range_succ, hi]
      simp only [List.flatMap_cons, e, List.length_append, List.length_cons, List.length_nil,
        ih (fun j hj => h j (by simp [hj]))]
      omega
  have last : row (n+1) n = [] := by
    simp [row, List.filter_eq_nil_iff]
  change ((List.range (n+1)).flatMap (row (n+1))).length = _
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, last, List.append_nil,
    grow _ (fun i hi => List.mem_range.mp hi), List.length_range]
  rfl

theorem pairs_count (n : ℕ) : 2 * (iswPairs n).length = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_succ, Nat.add_sub_cancel, Nat.succ_mul n n, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.mul_succ (m + 1) m]
      omega

theorem pairs_square (n : ℕ) : 2 * (iswPairs n).length + n = n * n := by
  rw [pairs_count]
  cases n with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel, Nat.mul_succ (m + 1) m]

theorem xorSum_symmetric (m : Fin n → Fin n → BitVec k) (hd : ∀ i, m i i = 0)
    (hs : ∀ i j, m i j = m j i) : xorSum (fun i => xorSum (m i)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i j => m i.succ j.succ) (fun i => hd _) (fun i j => hs _ _)
    rw [xorSum_succ, xorSum_succ (m 0), hd]
    simp only [xorSum_succ (m (Fin.succ _)), xorSum_xor, h, hs (Fin.succ _) 0]
    simp

theorem xorSum_and (a : BitVec k) (b : Fin n → BitVec k) :
    xorSum (fun i => a &&& b i) = a &&& xorSum b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ b, ih (fun j => b j.succ)]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp
    cases a.getLsbD i <;> simp

theorem xorSum_matrix (a b : Fin n → BitVec k) (m : Fin n → Fin n → BitVec k)
    (hd : ∀ i, m i i = a i &&& b i)
    (hs : ∀ i j, i.val < j.val → m i j ^^^ m j i = (a i &&& b j) ^^^ (a j &&& b i)) :
    xorSum (fun i => xorSum (m i)) = xorSum a &&& xorSum b := by
  let d := fun i j => m i j ^^^ (a i &&& b j)
  have diag (i) : d i i = 0 := by simp [d, hd]
  have upper (i j : Fin n) (h : i.val < j.val) : d i j = d j i := by
    have e := congrArg (fun z => m i j ^^^ z ^^^ (a j &&& b i)) (hs i j h)
    simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at e
    simpa [d, BitVec.xor_assoc] using e.symm
  have symm (i j) : d i j = d j i := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact upper i j h
    · rw [Fin.ext h]
    · exact (upper j i h).symm
  have he := xorSum_symmetric d diag symm
  simp only [d, xorSum_xor, xorSum_and] at he
  have e : xorSum (fun i => a i &&& xorSum b) = xorSum a &&& xorSum b := by
    rw [BitVec.and_comm (xorSum a), ← xorSum_and]
    exact congrArg xorSum (funext fun _ => BitVec.and_comm _ _)
  rw [e] at he
  exact BitVec.xor_eq_zero_iff.mp he

abbrev Table := List ((ℕ × ℕ) × WireId)

theorem get_share (s : Word.State k (2 * n + r)) (u : Fin 2) (i : Fin n) :
    getWire (shareIds n u) i s = (shareId n u i, s) := by
  rw [BuildM.getWire_eq _ _ _ (by simp [shareIds])]
  simp [shareIds]

theorem valid_share (s : Word.State k (2 * n + r)) (u : Fin 2) (i : Fin n) :
    shareId n u i < 2 * n + r + s.size :=
  valid_shares s u u.isLt _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)

/-- Each pair of entries contains both cross products and the same mask. -/
def PairSpec (s : Word.State k (2 * n + r)) (table : Table) (i j : Fin n) : Prop :=
  ∃ a b, table.lookup (i.val, j.val) = some a ∧ table.lookup (j.val, i.val) = some b ∧
    a < 2 * n + r + s.size ∧ b < 2 * n + r + s.size ∧
    ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k),
      valAt s (inputs x ρ) a ^^^ valAt s (inputs x ρ) b =
        (x 0 i &&& x 1 j) ^^^ (x 0 j &&& x 1 i)

theorem run_pairs (s : Word.State k (2 * n + r)) (ps : List (ℕ × ℕ))
    (hp : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n) (hr : s.nextRand + ps.length ≤ r) :
    ∃ table t,
      iswPairsM (randId 2 n 0) (shareIds n 0) (shareIds n 1) ps s = (table, t) ∧
      Step s t (4 * ps.length) ps.length (2 * ps.length) ∧
      ∀ i j : Fin n, (i.val, j.val) ∈ ps → PairSpec t table i j := by
  induction ps generalizing s with
  | nil => exact ⟨[], s, rfl, by simpa using Step.refl s, by simp⟩
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    have h := hp (i,j) (by simp)
    change i < j ∧ j < n at h
    let u : Fin n := ⟨i, h.1.trans h.2⟩
    let v : Fin n := ⟨j, h.2⟩
    let a := randId 2 n 0 + s.nextRand
    obtain ⟨s₀, e₀, h₀⟩ := run_rand s (randId 2 n 0)
    obtain ⟨s₁, e₁, h₁, v₁⟩ := run_and s₀ (valid_share s₀ 0 u) (valid_share s₀ 1 v)
    have ha : a < 2 * n + r + s₁.size := by
      change 2 * n + s.nextRand < 2 * n + r + s₁.size
      rw [List.length_cons] at hr
      omega
    obtain ⟨s₂, e₂, h₂, v₂⟩ := run_xor s₁ ha h₁.last
    obtain ⟨s₃, e₃, h₃, v₃⟩ := run_and s₂ (valid_share s₂ 0 v) (valid_share s₂ 1 u)
    obtain ⟨s₄, e₄, h₄, v₄⟩ := run_xor s₃ (h₃.valid h₂.last) h₃.last
    have step := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
    obtain ⟨table, t, et, ht, htval⟩ :=
      ih s₄ (fun p hp' => hp p (by simp [hp'])) (by rw [step.rand]; simp at hr; omega)
    let b := 2 * n + r + s₃.size
    refine ⟨((i,j),a) :: ((j,i),b) :: table, t, ?_, ?_, ?_⟩
    · have eai := get_share s 0 u
      have eaj := get_share s 0 v
      have ebi := get_share s 1 u
      have ebj := get_share s 1 v
      simp only [Fin.val_zero, Fin.val_one, u, v, a] at eai eaj ebi ebj e₁ e₂ e₃
      simp only [iswPairsM, BuildM.bind_apply, BuildM.pure_apply, eai, eaj, ebi, ebj,
        e₀, e₁, e₂, e₃, e₄, et, a, b]
    · exact (step.trans ht).cast (by simp [Nat.mul_succ, Nat.add_comm]) (by simp [Nat.add_comm])
        (by simp [Nat.mul_succ, Nat.add_comm])
    · intro l m hl
      have hlt : l.val < m.val := (hp _ hl).1
      have hrev : (l.val, m.val) ≠ (j, i) := by simp; omega
      have hrev' : (m.val, l.val) ≠ (i, j) := by simp; omega
      by_cases he : (l.val,m.val) = (i,j)
      · have he₁ : l = u := Fin.ext (congrArg Prod.fst he)
        have he₂ : m = v := Fin.ext (congrArg Prod.snd he)
        subst l m
        have hkeep := ((h₂.trans h₃).trans h₄).trans ht
        refine ⟨a, b, by simp [u, v], by
          rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hrev']
          exact List.lookup_cons_self,
          hkeep.valid ha, ht.valid h₄.last, ?_⟩
        intro x ρ
        rw [hkeep.old _ _ ha, ht.old _ _ h₄.last, v₄, h₃.old _ _ h₂.last, v₃, v₂, v₁,
          valAt_share, valAt_share, valAt_share, valAt_share]
        simp [← BitVec.xor_assoc]
      · have he' : (m.val, l.val) ≠ (j, i) := fun h' => he (congrArg Prod.swap h')
        obtain ⟨c, d, hc, hd, hp'⟩ := htval l m ((List.mem_cons.mp hl).resolve_left he)
        refine ⟨c, d, ?_, ?_, hp'⟩
        · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hrev]
            using hc
        · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he', beq_eq_false_iff_ne.mpr hrev']
            using hd

theorem run_fold {N : ℕ} (s : Word.State k N) (c : WireId) (rs : List WireId)
    (hc : c < N + s.size) (hr : Valid s rs) :
    ∃ a t, rs.foldlM (fun z b => Word.xor z b) c s = (a,t) ∧ Step s t rs.length 0 0 ∧
      a < N + t.size ∧ ∀ x, valAt t x a =
        valAt s x c ^^^ (rs.map (valAt s x)).foldr (· ^^^ ·) 0 := by
  induction rs generalizing c s with
  | nil => exact ⟨c, s, rfl, Step.refl _, hc, by simp⟩
  | cons b rs ih =>
    have hb := hr b (by simp)
    have hrest : Valid s rs := fun a ha => hr a (by simp [ha])
    obtain ⟨u, eu, hu, vu⟩ := run_xor s hc hb
    obtain ⟨a, t, et, ht, ha, vt⟩ := ih u _ hu.last (hu.keep hrest)
    refine ⟨a, t, ?_, (hu.trans ht).cast (by simp [Nat.add_comm]) rfl rfl, ha, fun x => ?_⟩
    · simp only [List.foldlM_cons, BuildM.bind_apply, eu, et]
    · rw [vt, vu, hu.map hrest, List.map_cons, List.foldr_cons, BitVec.xor_assoc]

theorem entries (s : Word.State k (2 * n + r)) (table : Table)
    (hp : ∀ i j : Fin n, (i.val, j.val) ∈ iswPairs n → PairSpec s table i j) :
    ∃ e : ℕ → ℕ → WireId, ∀ i j, i < n → j < n → i ≠ j →
      table.lookup (i, j) = some (e i j) ∧ e i j < 2 * n + r + s.size := by
  have ex (i j : ℕ) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
      ∃ w, table.lookup (i,j) = some w ∧ w < 2 * n + r + s.size := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨a, _, ha, _, hvalid, _⟩ :=
        hp ⟨i,hi⟩ ⟨j,hj⟩ (mem_pairs.mpr ⟨h,hj⟩)
      exact ⟨a, ha, hvalid⟩
    · obtain ⟨_, b, _, hb, _, hvalid, _⟩ :=
        hp ⟨j,hj⟩ ⟨i,hi⟩ (mem_pairs.mpr ⟨h,hi⟩)
      exact ⟨b, hb, hvalid⟩
  choose! e he using ex
  exact ⟨e, he⟩

def matrix (s : Word.State k (2 * n + r)) (e : ℕ → ℕ → WireId)
    (x : Fin (2 * n + r) → BitVec k) (i j : ℕ) : BitVec k :=
  if i = j then valAt s x (shareId n 0 i) &&& valAt s x (shareId n 1 i)
  else valAt s x (e i j)

theorem map_range {α : Type} (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem xor_row (f : ℕ → BitVec k) (i : ℕ) (hi : i < n) :
    xorSum (fun j : Fin n => f j.val) =
      f i ^^^ (((List.range n).filter (· ≠ i)).map f).foldr (· ^^^ ·) 0 := by
  let : LeftCommutative (α := BitVec k) (· ^^^ ·) :=
    ⟨fun a b c => by rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]⟩
  have p := List.perm_cons_erase (List.mem_range.mpr hi)
  rw [List.nodup_range.erase_eq_filter, show (fun j => j != i) = (fun j => decide (j ≠ i)) from
    funext fun j => by simp [bne_eq, Bool.beq_eq_decide_eq]] at p
  rw [xorSum, ← map_range, (p.map f).foldr_eq (f := (· ^^^ ·)) 0]
  rfl

theorem run_rows (s : Word.State k (2 * n + r)) (table : Table)
    (e : ℕ → ℕ → WireId) (he : ∀ i j, i < n → j < n → i ≠ j →
      table.lookup (i, j) = some (e i j) ∧ e i j < 2 * n + r + s.size) :
    ∃ ys t, ((List.range n).mapM fun i => do
      let ai ← getWire (shareIds n 0) i
      let bi ← getWire (shareIds n 1) i
      let c ← Word.and ai bi
      let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
      rs.foldlM (fun c r => Word.xor c r) c) s = (ys, t) ∧
      Step s t (n * n) 0 n ∧ Valid t ys ∧ ys.length = n ∧
      ∀ x, ys.map (valAt t x) =
        List.ofFn (fun i : Fin n => xorSum (fun j : Fin n => matrix s e x i j)) := by
  let row := fun i => do
    let ai ← getWire (σ := wordSignature k) (inputCount := 2 * n + r) (shareIds n 0) i
    let bi ← getWire (shareIds n 1) i
    let c ← Word.and ai bi
    let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
    rs.foldlM (fun c r => Word.xor c r) c
  let v := fun x i => xorSum (fun j : Fin n => matrix s e x i j)
  suffices ∀ i ∈ List.range n, ∀ u g d, Step s u g 0 d →
      ∃ b t, row i u = (b, t) ∧ Step u t n 0 1 ∧ b < 2 * n + r + t.size ∧
        ∀ x, valAt t x b = v x i by
    obtain ⟨ys, t, et, ht, hy, hl, hv⟩ := run_mapM s (List.range n) row n 1 v this
    refine ⟨ys, t, et, by simpa using ht, hy, by simpa using hl, fun x => ?_⟩
    exact (hv x).trans (map_range (v x))
  intro i hi u g d hu
  have hin := List.mem_range.mp hi
  let l := (List.range n).filter (· ≠ i)
  have len : l.length = n - 1 := by
    have h := List.length_erase_of_mem hi
    rw [List.nodup_range.erase_eq_filter, List.length_range] at h
    simpa [l, bne_eq, Bool.beq_eq_decide_eq] using h
  have valid (j) (hj : j ∈ l) : j < n ∧ i ≠ j := by
    simp [l] at hj
    exact ⟨hj.1, Ne.symm hj.2⟩
  have hlook : l.filterMap (fun j => table.lookup (i, j)) = l.map (e i) :=
    List.filterMap_eq_map_iff_forall_eq_some.mpr fun j hj =>
      (he i j hin (valid j hj).1 (valid j hj).2).1
  have hvalid : Valid s (l.map (e i)) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact (he i j hin (valid j hj).1 (valid j hj).2).2
  let a : Fin n := ⟨i, hin⟩
  obtain ⟨z, ez, hz, vz⟩ := run_and u (valid_share u 0 a) (valid_share u 1 a)
  have keep := hu.trans hz
  obtain ⟨b, t, et, ht, hb, vt⟩ := run_fold z _ _ hz.last (keep.keep hvalid)
  refine ⟨b, t, ?_, (hz.trans ht).cast (by rw [List.length_map, len]; omega) rfl rfl,
    hb, fun x => ?_⟩
  · have eai := get_share u 0 a
    have ebi := get_share u 1 a
    simp only [Fin.val_zero, Fin.val_one, a] at eai ebi ez
    simp only [row, BuildM.bind_apply, eai, ebi, ez]
    rw [hlook, et]
  · rw [vt, vz, keep.map hvalid, hu.old _ _ (valid_share s 0 a), hu.old _ _ (valid_share s 1 a)]
    unfold v
    rw [xor_row _ i hin, List.map_map]
    have hm : l.map (valAt s x ∘ e i) = l.map (matrix s e x i) := by
      apply List.map_congr_left
      intro j hj
      simp [matrix, (valid j hj).2]
    rw [hm, matrix, ite_eq_left rfl]
    rfl

theorem matrix_value (s : Word.State k (2 * n + r)) (table : Table)
    (hp : ∀ i j : Fin n, (i.val, j.val) ∈ iswPairs n → PairSpec s table i j)
    (e : ℕ → ℕ → WireId) (he : ∀ i j, i < n → j < n → i ≠ j →
      table.lookup (i, j) = some (e i j) ∧ e i j < 2 * n + r + s.size)
    (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k) :
    xorSum (fun i : Fin n => xorSum (fun j : Fin n => matrix s e (inputs x ρ) i j)) =
      xorSum (x 0) &&& xorSum (x 1) := by
  apply xorSum_matrix
  · intro i
    rw [matrix, ite_eq_left rfl]
    exact congrArg₂ (· &&& ·) (valAt_share s x ρ 0 i) (valAt_share s x ρ 1 i)
  · intro i j hij
    obtain ⟨a, b, ha, hb, _, _, hv⟩ := hp i j (mem_pairs.mpr ⟨hij, j.isLt⟩)
    have hea := Option.some.inj ((he _ _ i.isLt j.isLt hij.ne).1.symm.trans ha)
    have heb := Option.some.inj ((he _ _ j.isLt i.isLt hij.ne').1.symm.trans hb)
    simp only [matrix, hij.ne, hij.ne', ↓reduceIte, hea, heb, hv]

theorem run_body (n k : ℕ) :
    ∃ ys t, (iswMulBody n k).run' = ([ys], t) ∧
      Step (BuildState.empty _ _) t (4 * (iswPairs n).length + n * n)
        (n * (n - 1) / 2) (n * n) ∧
      Valid t ys ∧ ys.length = n ∧
      ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin (n * (n - 1) / 2) → BitVec k),
        (ys.map (valAt t (inputs x ρ))).foldr (· ^^^ ·) 0 = xorSum (x 0) &&& xorSum (x 1) := by
  let s := BuildState.empty (wordSignature k) (2 * n + n * (n - 1) / 2)
  have hcnt := pairs_count n
  obtain ⟨table, u, eu, hu, hp⟩ := run_pairs s (iswPairs n)
    (fun ⟨_,_⟩ h => mem_pairs.mp h) (by simp [s, BuildState.empty]; omega)
  obtain ⟨e, he⟩ := entries u table hp
  obtain ⟨ys, t, et, ht, hy, hl, hv⟩ := run_rows u table e he
  refine ⟨ys, t, ?_, (hu.trans ht).cast rfl (by omega) (pairs_square n), hy, hl, fun x ρ => ?_⟩
  · have len : (shareIds n 0).length = n := by simp [shareIds]
    change iswMulBody n k s = _
    simp only [iswMulBody, iswMulM, BuildM.bind_apply, BuildM.pure_apply, len, eu, et]
  · rw [hv]
    exact matrix_value u table hp e he x ρ

/-! ### Coupling the random words -/

abbrev Shares (n k : ℕ) := Fin 2 → Fin n → BitVec k
abbrev Shift (n k : ℕ) := Fin n → Fin n → BitVec k

inductive Mode
  | raw
  | partialSum
  | full
  deriving DecidableEq

/-- A row covers its diagonal product and every prefix of its XOR computation. -/
inductive Tag (n : ℕ)
  | row (i : Fin n)
  | product (i j : Fin n)
  | masked (i j : Fin n) (mode : Mode)
  deriving DecidableEq

def diff (x y : Shares n k) (i j : Fin n) : BitVec k :=
  (x 0 i &&& x 1 j) ^^^ (y 0 i &&& y 1 j)

def cross (x y : Shares n k) (i j : Fin n) : BitVec k :=
  diff x y i j ^^^ diff x y j i

def maskDiff (x y : Shares n k) (q : Shift n k) (i j : Fin n) : Mode → BitVec k
  | .raw => q i j
  | .partialSum => q i j ^^^ diff x y i j
  | .full => q i j ^^^ cross x y i j

def entryDiff (x y : Shares n k) (q : Shift n k) (i j : Fin n) : BitVec k :=
  if i = j then diff x y i i
  else if i < j then q i j else q j i ^^^ cross x y j i

def Safe (x y : Shares n k) (q : Shift n k) : Tag n → Prop
  | .row i => x 0 i = y 0 i ∧ x 1 i = y 1 i ∧ ∀ j, entryDiff x y q i j = 0
  | .product i j => diff x y i j = 0
  | .masked i j m => maskDiff x y q i j m = 0

def demand (P : Finset (Tag n)) (u : Fin 2) : Tag n → Fin n
  | .row i => i
  | .product i j => if u = 0 then i else j
  | .masked i j m =>
      if .row i ∈ P then j else if .row j ∈ P then i
      else if m = .full then (if u = 0 then j else i) else if u = 0 then i else j

def baseline (P : Finset (Tag n)) (x y : Shares n k) (i j : Fin n) : BitVec k :=
  if .row i ∈ P ∨ .masked i j .raw ∈ P ∨ .masked i j .partialSum ∈ P then 0
  else cross x y i j

theorem baseline_safe (P : Finset (Tag n)) (x y : Shares n k)
    (hx : AgreeOn (fun u => P.image (demand P u)) x y) :
    ∀ t ∈ P, Safe x y (baseline P x y) t := by
  have read (t) (ht : t ∈ P) (u) := hx u _ (Finset.mem_image_of_mem (demand P u) ht)
  have row (i) (hi : Tag.row i ∈ P) (u) : x u i = y u i := read _ hi u
  have equal (i j) (hi : x 0 i = y 0 i) (hj : x 1 j = y 1 j) : diff x y i j = 0 := by
    simp [diff, hi, hj]
  have both (i j m) (hm : Tag.masked i j m ∈ P) (h : Tag.row i ∈ P ∨ Tag.row j ∈ P) :
      diff x y i j = 0 ∧ cross x y i j = 0 := by
    have hboth (u) : x u i = y u i ∧ x u j = y u j := by
      by_cases hi : Tag.row i ∈ P
      · exact ⟨row _ hi _, by simpa [demand, hi] using read _ hm u⟩
      · have hj := h.resolve_left hi
        exact ⟨by simpa [demand, hi, hj] using read _ hm u, row _ hj _⟩
    have d := equal _ _ (hboth 0).1 (hboth 1).2
    have d' := equal _ _ (hboth 0).2 (hboth 1).1
    exact ⟨d, by simp [cross, d, d']⟩
  have front (i j m) (hm : Tag.masked i j m ∈ P) (hn : m ≠ .full) :
      diff x y i j = 0 := by
    by_cases h : Tag.row i ∈ P ∨ Tag.row j ∈ P
    · exact (both _ _ _ hm h).1
    simp only [not_or] at h
    exact equal _ _ (by simpa [demand, h.1, h.2, hn] using read _ hm 0)
      (by simpa [demand, h.1, h.2, hn] using read _ hm 1)
  intro t ht
  cases t with
  | product i j =>
    exact equal i j (by simpa [demand] using read _ ht 0) (by simpa [demand] using read _ ht 1)
  | row i =>
    refine ⟨row _ ht _, row _ ht _, fun j => ?_⟩
    unfold entryDiff
    split
    · exact equal _ _ (row _ ht _) (row _ ht _)
    split
    · simp [baseline, ht]
    unfold baseline
    split
    · rename_i h
      rcases h with hj|hr|hp
      · simp [cross, equal _ _ (row _ hj 0) (row _ ht 1), equal _ _ (row _ ht 0) (row _ hj 1)]
      · simp [(both _ _ _ hr (.inr ht)).2]
      · simp [(both _ _ _ hp (.inr ht)).2]
    · simp
  | masked i j m =>
    cases m with
    | raw => simp [Safe, maskDiff, baseline, ht]
    | partialSum => simp [Safe, maskDiff, baseline, ht, front _ _ _ ht (by decide)]
    | full =>
      change baseline P x y i j ^^^ cross x y i j = 0
      by_cases h : Tag.row i ∈ P ∨ Tag.row j ∈ P
      · simp [baseline, (both _ _ _ ht h).2]
      simp only [not_or] at h
      have rev := equal j i (by simpa [demand, h.1, h.2] using read _ ht 0)
        (by simpa [demand, h.1, h.2] using read _ ht 1)
      unfold baseline
      split
      · rename_i hh
        rcases hh with hi|hr|hp
        · exact (h.1 hi).elim
        · simp [cross, rev, front _ _ _ hr (by decide)]
        · simp [cross, rev, front _ _ _ hp (by decide)]
      · simp

theorem xorSum_single (a : Fin n) (v : BitVec k) :
    xorSum (fun i : Fin n => if i = a then v else 0) = v := by
  have zeros (m : ℕ) : xorSum (fun _ : Fin m => (0 : BitVec k)) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [xorSum_succ, ih]; simp
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [xorSum_succ]
    cases a using Fin.cases with
    | zero =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, zeros]
      simp
    | succ a => simpa [Ne.symm (Fin.succ_ne_zero a)] using ih a

def blocked (O : Finset (Fin n)) : Tag n → Fin n
  | .row i => i
  | .product i _ => i
  | .masked i j _ => if i ∈ O then j else i

/-- For fewer than `n` tags and outputs together, a free row gives a mask shift
when the inputs agree on the requested shares. -/
theorem coupling (P : Finset (Tag n)) (O : Finset (Fin n)) (h : P.card + O.card < n)
    (x y : Shares n k) (hx : AgreeOn (fun u => P.image (demand P u)) x y) :
    ∃ q : Shift n k, (∀ t ∈ P, Safe x y q t) ∧
      ∀ i ∈ O, xorSum (entryDiff x y q i) = 0 := by
  have hc : (P.image (blocked O) ∪ O).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le _)) h
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [Finset.mem_union, not_or] at ha
  have free (t) (ht : t ∈ P) : blocked O t ≠ a :=
    fun e => ha.1 (Finset.mem_image.mpr ⟨t, ht, e⟩)
  let q := baseline P x y
  let c := fun i => if i ∈ O then xorSum (entryDiff x y q i) else 0
  let q' := fun i j => q i j ^^^ (if i = a then c j else if j = a then c i else 0)
  have change (i j) (hi : i ≠ a) :
      entryDiff x y q' i j = entryDiff x y q i j ^^^ (if j = a then c i else 0) := by
    by_cases he : i = j
    · subst j
      simp [entryDiff, hi]
    by_cases hij : i < j
    · simp [entryDiff, he, hij, q', hi]
    simp only [entryDiff, he, hij, q', hi, ↓reduceIte]
    rw [BitVec.xor_assoc, BitVec.xor_comm _ (cross _ _ _ _), ← BitVec.xor_assoc]
  refine ⟨q', ?_, ?_⟩
  · intro t ht
    have ht' : Safe x y q t := baseline_safe P x y hx _ ht
    cases t with
    | product i j => exact ht'
    | row i =>
      have hi : i ≠ a := free _ ht
      have hc' : c i = 0 := by
        simp only [c]
        split
        · rw [funext ht'.2.2]
          simpa using xorSum_single a (0 : BitVec k)
        · rfl
      refine ⟨ht'.1, ht'.2.1, fun j => ?_⟩
      rw [change i j hi, ht'.2.2 j, hc']
      simp
    | masked i j m =>
      have hf : (if i ∈ O then j else i) ≠ a := free _ ht
      have he : q' i j = q i j := by
        by_cases hi : i ∈ O
        · have hij : j ≠ a := by simpa [hi] using hf
          have hia : i ≠ a := fun hia => ha.2 (hia ▸ hi)
          simp [q', hij, hia]
        · have hia : i ≠ a := by simpa [hi] using hf
          simp [q', hia, c, hi]
      cases m <;> simp only [Safe, maskDiff, he] at ht' ⊢ <;> exact ht'
  · intro i hi
    have hia : i ≠ a := fun hia => ha.2 (hia ▸ hi)
    rw [funext (fun j => change i j hia), xorSum_xor, xorSum_single]
    simp [c, hi]

/-! ### Wire classification -/

abbrev Alloc (n r : ℕ) := Fin r → Fin n × Fin n

def shifted (f : Alloc n r) (q : Shift n k) (ρ : Fin r → BitVec k) (u : Fin r) : BitVec k :=
  ρ u ^^^ q (f u).1 (f u).2

/-- Turn a mask shift into a permutation of the random tapes for allocation `f`. -/
def shiftEquiv (f : Alloc n r) (q : Shift n k) :
    (Fin r → BitVec k) ≃ (Fin r → BitVec k) :=
  Function.Involutive.toPerm (shifted f q) (by
    intro ρ
    funext u
    simp [shifted, BitVec.xor_assoc])

def Color (f : Alloc n r) (s : Word.State k (2 * n + r)) (a : WireId) (tag : Tag n) : Prop :=
  ∀ x y q ρ, Safe x y q tag →
    valAt s (inputs x ρ) a = valAt s (inputs y (shifted f q ρ)) a

def Covered (f : Alloc n r) (s : Word.State k (2 * n + r)) : Prop :=
  ∀ a, a < 2 * n + r + s.size → ∃ tag, Color f s a tag

def Delta (f : Alloc n r) (s : Word.State k (2 * n + r)) (a : WireId)
    (d : Shares n k → Shares n k → Shift n k → BitVec k) : Prop :=
  ∀ x y q ρ, valAt s (inputs x ρ) a ^^^ valAt s (inputs y (shifted f q ρ)) a = d x y q

section Trace

variable {s t : Word.State k (2 * n + r)} {f : Alloc n r} {a b g l d : ℕ} {tag : Tag n}
variable {δ ε : Shares n k → Shares n k → Shift n k → BitVec k}

theorem Color.keep (hc : Color f s a tag) (h : Step s t g l d) (ha : a < 2 * n + r + s.size) :
    Color f t a tag := by
  intro x y q ρ hx
  rw [h.old _ _ ha, h.old _ _ ha, hc _ _ _ _ hx]

theorem Delta.keep (hd : Delta f s a δ) (h : Step s t g l d) (ha : a < 2 * n + r + s.size) :
    Delta f t a δ := by
  intro x y q ρ
  rw [h.old _ _ ha, h.old _ _ ha, hd]

theorem Delta.color (hd : Delta f s a δ) (h : ∀ x y q, Safe x y q tag → δ x y q = 0) :
    Color f s a tag := by
  intro x y q ρ hx
  exact BitVec.xor_eq_zero_iff.mp ((hd x y q ρ).trans (h x y q hx))

theorem Covered.push (hs : Covered f s) (h : Step s t 1 l d)
    (hc : Color f t (2 * n + r + s.size) tag) : Covered f t := by
  intro w hw
  rw [h.size] at hw
  by_cases he : w = 2 * n + r + s.size
  · exact ⟨tag, he.symm ▸ hc⟩
  have hold : w < 2 * n + r + s.size := by omega
  obtain ⟨p, hp⟩ := hs w hold
  exact ⟨p, hp.keep h hold⟩

theorem delta_rand (s : Word.State k (2 * n + r)) (f : Alloc n r) (u : Fin r) :
    Delta f s (randId 2 n u) (fun _ _ q => q (f u).1 (f u).2) := by
  intro x y q ρ
  rw [valAt_rand, valAt_rand]
  simp [shifted, ← BitVec.xor_assoc]

theorem delta_product (i j : Fin n) (f : Alloc n r)
    (h : ∀ x, valAt t x a = valAt s x (shareId n (0 : Fin 2) i) &&&
      valAt s x (shareId n (1 : Fin 2) j)) :
    Delta f t a (fun x y _ => diff x y i j) := by
  intro x y q ρ
  rw [h, h, valAt_share, valAt_share, valAt_share, valAt_share]
  rfl

theorem xor_four (a b c d : BitVec k) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_comm b, BitVec.xor_assoc,
    BitVec.xor_assoc]

theorem Delta.gate {c : WireId} (ha : Delta f s a δ) (hb : Delta f s b ε)
    (h : ∀ x, valAt t x c = valAt s x a ^^^ valAt s x b) :
    Delta f t c (fun x y q => δ x y q ^^^ ε x y q) := by
  intro x y q ρ
  rw [h, h, xor_four, ha, hb]

theorem covered_inputs (f : Alloc n r) :
    Covered (k := k) f (BuildState.empty _ _) := by
  intro a ha
  change a < 2 * n + r at ha
  cases he : stdSrc 2 n r ⟨a,ha⟩ with
  | inl p =>
    refine ⟨.row p.2, ?_⟩
    intro x y q ρ hx
    rw [valAt_input _ _ _ ha, valAt_input _ _ _ ha, inputs, inputs, he]
    change x p.1 p.2 = y p.1 p.2
    have h : p.1 = 0 ∨ p.1 = 1 := by omega
    rcases h with h|h
    · rw [h]; exact hx.1
    · rw [h]; exact hx.2.1
  | inr u =>
    refine ⟨.masked (f u).1 (f u).2 .raw, ?_⟩
    intro x y q ρ hx
    rw [valAt_input _ _ _ ha, valAt_input _ _ _ ha, inputs, inputs, he]
    change ρ u = ρ u ^^^ q (f u).1 (f u).2
    change q (f u).1 (f u).2 = 0 at hx
    simp [hx]

end Trace

def Assigned (f : Alloc n r) (off : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ (u : Fin r) (i : ℕ) (hi : i < ps.length), u.val = off + i →
    ((f u).1.val, (f u).2.val) = ps[i]

theorem allocation (n r : ℕ) (h : r = (iswPairs n).length) :
    ∃ f : Alloc n r, Assigned f 0 (iswPairs n) := by
  let p := fun u : Fin r => (iswPairs n)[u.val]'(h ▸ u.isLt)
  have bound (u) : (p u).1 < (p u).2 ∧ (p u).2 < n :=
    mem_pairs.mp (List.getElem_mem (l := iswPairs n) (n := u.val) (by rw [← h]; exact u.isLt))
  refine ⟨fun u => (⟨_, (bound u).1.trans (bound u).2⟩, ⟨_, (bound u).2⟩), ?_⟩
  intro u i hi he
  simp only [Nat.zero_add] at he
  subst i
  rfl

def PairDelta (f : Alloc n r) (s : Word.State k (2 * n + r)) (table : Table) (i j : Fin n) :
    Prop :=
  ∃ a b, table.lookup (i.val,j.val) = some a ∧ table.lookup (j.val,i.val) = some b ∧
    Delta f s a (fun _ _ q => q i j) ∧ Delta f s b (fun x y q => q i j ^^^ cross x y i j)

theorem trace_pairs (s : Word.State k (2 * n + r)) (ps : List (ℕ × ℕ))
    (hp : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n) (hr : s.nextRand + ps.length ≤ r)
    (f : Alloc n r) (hf : Assigned f s.nextRand ps) (hs : Covered f s)
    (table : Table) (t : Word.State k (2 * n + r))
    (et : iswPairsM (randId 2 n 0) (shareIds n 0) (shareIds n 1) ps s = (table,t)) :
    Covered f t ∧ ∀ i j : Fin n, (i.val, j.val) ∈ ps → PairDelta f t table i j := by
  induction ps generalizing s table t with
  | nil =>
    simp only [iswPairsM, BuildM.pure_apply] at et
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj et
    exact ⟨hs, by simp⟩
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    have h := hp (i,j) (by simp)
    change i < j ∧ j < n at h
    let u : Fin n := ⟨i, h.1.trans h.2⟩
    let v : Fin n := ⟨j, h.2⟩
    rw [List.length_cons] at hr
    let z : Fin r := ⟨s.nextRand, by omega⟩
    have hfz : f z = (u,v) := by
      have he := hf z 0 (by simp) rfl
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
    let a := randId 2 n 0 + s.nextRand
    obtain ⟨s₀, e₀, h₀⟩ := run_rand s (randId 2 n 0)
    obtain ⟨s₁, e₁, h₁, v₁⟩ := run_and s₀ (valid_share s₀ 0 u) (valid_share s₀ 1 v)
    have ha : a < 2 * n + r + s₁.size := by
      change 2 * n + s.nextRand < 2 * n + r + s₁.size
      omega
    obtain ⟨s₂, e₂, h₂, v₂⟩ := run_xor s₁ ha h₁.last
    obtain ⟨s₃, e₃, h₃, v₃⟩ := run_and s₂ (valid_share s₂ 0 v) (valid_share s₂ 1 u)
    obtain ⟨s₄, e₄, h₄, v₄⟩ := run_xor s₃ (h₃.valid h₂.last) h₃.last
    have hs₀ : Covered f s₀ := by
      intro w hw
      rw [h₀.size] at hw
      obtain ⟨p,hp⟩ := hs w hw
      exact ⟨p,hp.keep h₀ hw⟩
    have d₀ : Delta f s₁ a (fun _ _ q => q u v) := by
      have d := delta_rand s₁ f z
      rw [hfz] at d
      exact d
    have d₁ := delta_product u v f v₁
    have d₂ := d₀.gate d₁ v₂
    have d₃ := delta_product v u f v₃
    have d₄ : Delta f s₄ (2*n+r+s₃.size) (fun x y q => q u v ^^^ cross x y u v) := by
      simpa only [cross, BitVec.xor_assoc] using (d₂.keep h₃ h₂.last).gate d₃ v₄
    have hs₁ := hs₀.push h₁ (d₁.color (tag := .product u v) (fun _ _ _ h => h))
    have hs₂ := hs₁.push h₂ (d₂.color (tag := .masked u v .partialSum) (fun _ _ _ h => h))
    have hs₃ := hs₂.push h₃ (d₃.color (tag := .product v u) (fun _ _ _ h => h))
    have hs₄ := hs₃.push h₄ (d₄.color (tag := .masked u v .full) (fun _ _ _ h => h))
    have hr₄ : s₄.nextRand = s.nextRand + 1 := by
      rw [h₄.rand, h₃.rand, h₂.rand, h₁.rand, h₀.rand]
    have hf₄ : Assigned f s₄.nextRand ps := by
      intro z' l hl he
      exact hf z' (l+1) (by simp [hl]) (by omega)
    have hp' : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n := fun p h => hp p (by simp [h])
    obtain ⟨tail, w, ew, hw, _⟩ := run_pairs s₄ ps hp' (by omega)
    obtain ⟨hc, ht⟩ := ih s₄ hp' (by omega) hf₄ hs₄ tail w ew
    have eai := get_share s 0 u
    have eaj := get_share s 0 v
    have ebi := get_share s 1 u
    have ebj := get_share s 1 v
    simp only [Fin.val_zero, Fin.val_one, u, v, a] at eai eaj ebi ebj e₁ e₂ e₃
    simp only [iswPairsM, BuildM.bind_apply, BuildM.pure_apply, eai, eaj, ebi, ebj,
      e₀, e₁, e₂, e₃, e₄, ew] at et
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj et
    refine ⟨hc, fun l m hl => ?_⟩
    have hlt : l.val < m.val := (hp _ hl).1
    have hrev : (l.val, m.val) ≠ (j, i) := by simp; omega
    have hrev' : (m.val, l.val) ≠ (i, j) := by simp; omega
    by_cases he : (l.val,m.val) = (i,j)
    · have he₁ : l = u := Fin.ext (congrArg Prod.fst he)
      have he₂ : m = v := Fin.ext (congrArg Prod.snd he)
      subst l m
      refine ⟨a, _, List.lookup_cons_self, ?_,
        d₀.keep (((h₂.trans h₃).trans h₄).trans hw) ha, d₄.keep hw h₄.last⟩
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hrev']
      exact List.lookup_cons_self
    · have he' : (m.val, l.val) ≠ (j, i) := fun h' => he (congrArg Prod.swap h')
      obtain ⟨c, d, hc', hd, hp''⟩ := ht l m ((List.mem_cons.mp hl).resolve_left he)
      refine ⟨c, d, ?_, ?_, hp''⟩
      · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hrev]
          using hc'
      · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he', beq_eq_false_iff_ne.mpr hrev']
          using hd

theorem trace_fold {f : Alloc n r} {tag : Tag n} (s : Word.State k (2 * n + r))
    (c : WireId) (rs : List WireId) (hs : Covered f s)
    (hc : c < 2 * n + r + s.size) (hr : Valid s rs)
    (hcol : Color f s c tag) (hrcol : ∀ a ∈ rs, Color f s a tag) :
    Covered f (rs.foldlM (fun z b => Word.xor z b) c s).2 := by
  induction rs generalizing s c with
  | nil => exact hs
  | cons b rs ih =>
    have hb := hr b (by simp)
    have hrest : Valid s rs := fun a ha => hr a (by simp [ha])
    obtain ⟨u, eu, hu, vu⟩ := run_xor s hc hb
    have hnew : Color f u (2 * n + r + s.size) tag := by
      intro x y q ρ hx
      rw [vu, vu, hcol _ _ _ _ hx, hrcol b (by simp) _ _ _ _ hx]
    rw [List.foldlM_cons, BuildM.bind_apply, eu]
    exact ih u _ (hs.push hu hnew) hu.last (hu.keep hrest) hnew
      (fun a ha => (hrcol a (by simp [ha])).keep hu (hrest _ ha))

section Rows

variable {f : Alloc n r} {s : Word.State k (2 * n + r)} {table : Table}
variable {e : ℕ → ℕ → WireId}
variable (he : ∀ i j, i < n → j < n → i ≠ j →
  table.lookup (i, j) = some (e i j) ∧ e i j < 2 * n + r + s.size)
variable (hp : ∀ i j : Fin n, (i.val, j.val) ∈ iswPairs n → PairDelta f s table i j)

include he hp

theorem entry_delta (i j : Fin n) (h : i ≠ j) :
    Delta f s (e i j) (fun x y q => entryDiff x y q i j) := by
  rcases lt_or_gt_of_ne h with hij|hji
  · obtain ⟨a, _, ha, _, da, _⟩ := hp i j (mem_pairs.mpr ⟨hij,j.isLt⟩)
    have ea := Option.some.inj ((he _ _ i.isLt j.isLt (Fin.val_ne_of_ne h)).1.symm.trans ha)
    simpa only [entryDiff, h, hij, ↓reduceIte, ea] using da
  · obtain ⟨_, b, _, hb, _, db⟩ := hp j i (mem_pairs.mpr ⟨hji,i.isLt⟩)
    have eb := Option.some.inj ((he _ _ i.isLt j.isLt (Fin.val_ne_of_ne h)).1.symm.trans hb)
    simpa only [entryDiff, h, Nat.not_lt.mpr (Fin.le_iff_val_le_val.mp hji.le),
      not_lt_of_ge hji.le, ↓reduceIte, eb] using db

theorem matrix_delta (x y : Shares n k) (q : Shift n k) (ρ : Fin r → BitVec k)
    (i j : Fin n) :
    matrix s e (inputs x ρ) i j ^^^ matrix s e (inputs y (shifted f q ρ)) i j =
      entryDiff x y q i j := by
  by_cases h : i = j
  · subst j
    simp only [matrix, entryDiff, ↓reduceIte]
    have va (x : Shares n k) (ρ : Fin r → BitVec k) :
        valAt s (inputs x ρ) (shareId n 0 i) = x 0 i := valAt_share s x ρ 0 i
    have vb (x : Shares n k) (ρ : Fin r → BitVec k) :
        valAt s (inputs x ρ) (shareId n 1 i) = x 1 i := valAt_share s x ρ 1 i
    rw [va, va, vb, vb]
    rfl
  · simp only [matrix, Fin.val_ne_of_ne h, ↓reduceIte]
    exact entry_delta he hp i j h x y q ρ

omit he hp in
def rowM (n : ℕ) (table : Table) (i : ℕ) :
    BuildM (wordSignature k) (2 * n + r) WireId := do
  let ai ← getWire (shareIds n 0) i
  let bi ← getWire (shareIds n 1) i
  let c ← Word.and ai bi
  let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
  rs.foldlM (fun c r => Word.xor c r) c

theorem trace_row {u : Word.State k (2 * n + r)} {g d : ℕ} (hu : Step s u g 0 d)
    (hc : Covered f u) (i : ℕ) (hi : i < n) :
    ∃ w t l, rowM n table i u = (w,t) ∧ Step u t l 0 1 ∧ Covered f t := by
  let a : Fin n := ⟨i, hi⟩
  let l := (List.range n).filter (· ≠ i)
  have valid (j) (hj : j ∈ l) : j < n ∧ i ≠ j := by
    simp [l] at hj
    exact ⟨hj.1, Ne.symm hj.2⟩
  have hlook : l.filterMap (fun j => table.lookup (i, j)) = l.map (e i) :=
    List.filterMap_eq_map_iff_forall_eq_some.mpr fun j hj =>
      (he i j hi (valid j hj).1 (valid j hj).2).1
  have hvalid : Valid s (l.map (e i)) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact (he i j hi (valid j hj).1 (valid j hj).2).2
  obtain ⟨z, ez, hz, vz⟩ := run_and u (valid_share u 0 a) (valid_share u 1 a)
  have keep := hu.trans hz
  have cz : Color f z (2 * n + r + u.size) (.row a) := by
    refine (delta_product a a f vz).color ?_
    intro x y q h
    simp [diff, h.1, h.2.1]
  have cr : ∀ b ∈ l.map (e i), Color f z b (.row a) := by
    intro b hb
    apply Color.keep _ keep (hvalid b hb)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    let v : Fin n := ⟨j,(valid j hj).1⟩
    have hn : a ≠ v := fun h => (valid j hj).2 (congrArg Fin.val h)
    exact (entry_delta he hp a v hn).color (fun _ _ _ h => h.2.2 v)
  have ct := trace_fold z _ _ (hc.push hz cz) hz.last (keep.keep hvalid) cz cr
  obtain ⟨b, t, et, ht, _⟩ := run_fold z _ _ hz.last (keep.keep hvalid)
  rw [et] at ct
  refine ⟨b, t, _, ?_, hz.trans ht, ct⟩
  have eai := get_share u 0 a
  have ebi := get_share u 1 a
  simp only [Fin.val_zero, Fin.val_one, a] at eai ebi ez
  simp only [rowM, BuildM.bind_apply, eai, ebi, ez]
  rw [hlook, et]

theorem trace_rows (hc : Covered f s) :
    Covered f (((List.range n).mapM (rowM n table)) s).2 := by
  suffices ∀ (xs : List ℕ), (∀ i ∈ xs, i < n) → ∀ u g d, Step s u g 0 d →
      Covered f u → Covered f ((xs.mapM (rowM n table)) u).2 from
    this _ (fun _ h => List.mem_range.mp h) s 0 0 (.refl _) hc
  intro xs
  induction xs with
  | nil => exact fun _ _ _ _ _ h => h
  | cons i xs ih =>
    intro hi u g d hu cu
    obtain ⟨w, t, l, et, ht, ct⟩ := trace_row he hp hu cu i (hi i (by simp))
    simp only [List.mapM_cons, BuildM.bind_apply, et, BuildM.pure_apply]
    exact ih (fun j h => hi j (by simp [h])) t _ _ (hu.trans ht) ct

end Rows

theorem trace_body (n k : ℕ) :
    ∃ f : Alloc n (n * (n - 1) / 2), Covered f (iswMulBody n k).run'.2 ∧
      ∀ (x y : Shares n k) (q : Shift n k) (ρ : Fin (n * (n - 1) / 2) → BitVec k)
        (j : Fin 1) (i : Fin n),
        ((iswMul n k).toGadget (wordInterp k)).output x ρ j i ^^^
          ((iswMul n k).toGadget (wordInterp k)).output y (shifted f q ρ) j i =
            xorSum (entryDiff x y q i) := by
  let s := BuildState.empty (wordSignature k) (2 * n + n * (n - 1) / 2)
  have hcnt := pairs_count n
  obtain ⟨f, hf⟩ := allocation n (n * (n - 1) / 2) (by omega)
  have hr : s.nextRand + (iswPairs n).length ≤ n * (n - 1) / 2 := by
    simp [s, BuildState.empty]
    omega
  have h : ∀ p ∈ iswPairs n, p.1 < p.2 ∧ p.2 < n := fun ⟨_,_⟩ h => mem_pairs.mp h
  obtain ⟨table, u, eu, _, hp⟩ := run_pairs s (iswPairs n) h hr
  obtain ⟨cu, hu⟩ := trace_pairs s (iswPairs n) h hr f hf (covered_inputs f) table u eu
  obtain ⟨e, he⟩ := entries u table hp
  obtain ⟨ys, t, et, _, _, hl, hv⟩ := run_rows u table e he
  have eb : (iswMulBody n k).run' = ([ys], t) := by
    have len : (shareIds n 0).length = n := by simp [shareIds]
    change iswMulBody n k s = _
    simp only [iswMulBody, iswMulM, BuildM.bind_apply, BuildM.pure_apply, len, eu, et]
  refine ⟨f, ?_, ?_⟩
  · have hc := trace_rows he hu cu
    unfold rowM at hc
    rw [et] at hc
    rw [eb]
    exact hc
  · intro x y q ρ j i
    have out (z : Shares n k) (σ : Fin (n * (n - 1) / 2) → BitVec k) :
        ((iswMul n k).toGadget (wordInterp k)).output z σ j i =
          xorSum (fun l : Fin n => matrix u e (inputs z σ) i l) := by
      have ho := (output_list eb hl z σ j).trans (hv _)
      exact congrFun (List.ofFn_injective ho) i
    refine (congrArg₂ (· ^^^ ·) (out x ρ) (out y (shifted f q ρ))).trans ?_
    rw [← xorSum_xor]
    exact congrArg xorSum (funext (matrix_delta he hu x y q ρ i))

theorem wire_tags (n k : ℕ) (hn : 0 < n) (f : Alloc n (n * (n - 1) / 2))
    (hc : Covered f (iswMulBody n k).run'.2) :
    ∀ w, ∃ tag : Tag n, ∀ x y q ρ, Safe x y q tag →
      ((iswMul n k).toGadget (wordInterp k)).wire w x ρ =
        ((iswMul n k).toGadget (wordInterp k)).wire w y (shifted f q ρ) := by
  intro w
  cases w with
  | none => exact ⟨.row ⟨0,hn⟩, fun _ _ _ _ _ => rfl⟩
  | some w =>
    let a := Wire.toId w
    have ha : a < (iswMul n k).inputCount + (iswMul n k).size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    obtain ⟨tag, ht⟩ := hc a ha
    refine ⟨tag, fun x y q ρ h => ?_⟩
    have hv (z : Shares n k) (σ : Fin (n * (n - 1) / 2) → BitVec k) :
        ((iswMul n k).toGadget (wordInterp k)).wire (some w) z σ =
          valAt (iswMulBody n k).run'.2 (inputs z σ) a := by
      rw [← wire_val (o := n) (iswMulBody n k) z σ a]
      exact congrArg ((iswMul n k).wireValue (wordInterp k) z σ) (resolve_toId w).symm
    exact (hv x ρ).trans ((ht x y q ρ h).trans (hv y (shifted f q ρ)).symm)

theorem sni_of_tags {W : Type} [DecidableEq W]
    (G : Gadget (Fin 2) (Fin 1) n n (BitVec k) (Fin r → BitVec k) W)
    (hn : 0 < n) (f : Alloc n r)
    (hw : ∀ w, ∃ tag : Tag n, ∀ x y q ρ, Safe x y q tag →
      G.wire w x ρ = G.wire w y (shifted f q ρ))
    (ho : ∀ x y q ρ j i, G.output x ρ j i ^^^ G.output y (shifted f q ρ) j i =
      xorSum (entryDiff x y q i)) : IsSNI G (n - 1) := by
  choose tag htag using hw
  intro P O h
  let T := P.image tag
  let A := O.image Prod.snd
  have hT : T.card ≤ P.card := Finset.card_image_le
  have hA : A.card ≤ O.card := Finset.card_image_le
  refine ⟨fun u => T.image (demand T u), fun _ => Finset.card_image_le.trans hT, ?_⟩
  intro x y hx
  obtain ⟨q, ht, hout⟩ := coupling T A (by omega) x y hx
  refine sameDist_of_equiv (shiftEquiv f q) (fun ρ => ?_)
  funext w
  obtain ⟨w, hw⟩ := w
  change G.wire w y (shifted f q ρ) = G.wire w x ρ
  symm
  rcases Finset.mem_union.mp hw with hp|hp
  · exact htag w _ _ _ _ (ht _ (Finset.mem_image_of_mem tag hp))
  · obtain ⟨⟨j,i⟩, hij, rfl⟩ := Finset.mem_image.mp hp
    exact BitVec.xor_eq_zero_iff.mp
      ((ho x y q ρ j i).trans (hout i (Finset.mem_image_of_mem Prod.snd hij)))

end ISW

theorem iswMul_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (iswMulBody n k) = true := by
  obtain ⟨ys, t, et, ht, hy, hl, _⟩ := ISW.run_body n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hy hl

/-- The cost is `3 * n ^ 2 - 2 * n` gates. -/
theorem iswMul_size (n k : ℕ) : (iswMul n k).size + 2 * n = 3 * n * n := by
  obtain ⟨ys, t, et, ht, _⟩ := ISW.run_body n k
  have h := ISW.pairs_square n
  simp only [iswMul, MaskedCircuit.build, et, ht.size, BuildState.empty, Nat.mul_assoc]
  omega

/-- The Boolean masking count charges the `n ^ 2` word ANDs in this AND and XOR program. -/
theorem iswMul_xorNonlinearCount (n k : ℕ) : (iswMul n k).xorNonlinearCount = n * n := by
  obtain ⟨ys, t, et, ht, _⟩ := ISW.run_body n k
  have h := congrArg (fun s : Word.State k (2 * n + n * (n - 1) / 2) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  exact h.trans (ht.cost.trans (Nat.zero_add _))

/-- Correctness: the gadget computes the bitwise AND of the secrets. -/
theorem iswMul_implements (n k : ℕ) :
    Implements ((iswMul n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 &&& s 1) := by
  obtain ⟨ys, t, et, _, _, hl, hv⟩ := ISW.run_body n k
  intro x ρ i
  have h := Word.output_list et hl x ρ i
  exact (congrArg (List.foldr (· ^^^ ·) 0) h).trans (hv x ρ)

/-- The ISW multiplication is `(n - 1)`-SNI (Barthe et al., CCS 2016). -/
theorem iswMul_isSNI (n k : ℕ) : IsSNI ((iswMul n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : 0 < n
  · obtain ⟨f, hc, ho⟩ := ISW.trace_body n k
    exact ISW.sni_of_tags _ hn f (ISW.wire_tags n k hn f hc) ho
  · rw [show n - 1 = 0 by omega]
    exact isSNI_zero _

/-- For inputs that agree on the simulator's shares, each tape for the first input
has a matching tape for the second input with the same probed values. -/
private theorem exists_rand_of_simulatable {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R]
    [DecidableEq V] {G : Gadget ι κ nI nO V R W} {P : Finset W} {S : ι → Finset (Fin nI)}
    (h : Simulatable (G.obs P) S) {x x' : ι → Fin nI → V} (hx : AgreeOn S x x') (r : R) :
    ∃ r', ∀ w ∈ P, G.wire w x' r' = G.wire w x r := by
  obtain ⟨e, he⟩ := (h x x' hx).exists_equiv
  exact ⟨e r, fun w hw => congrFun (he r) ⟨w, hw⟩⟩

/-- A set with at most one element does not contain two different elements. -/
private theorem not_mem_or_of_card_le_one {α : Type*} {B : Finset α} (hB : B.card ≤ 1)
    {a b : α} (hab : a ≠ b) : a ∉ B ∨ b ∉ B := by
  by_contra h
  push Not at h
  exact hab (Finset.card_le_one.mp hB a h.1 b h.2)

/-- Assume distinct `z` and `o` with `f z o = z`, `f o z = z` and `f o o = o`.
With nonempty randomness, a wire carrying `f` on distinct indices of the two inputs
precludes PINI at order one. -/
private theorem not_isPINI_of_cross {κ V R W : Type*} {n : ℕ} [Fintype κ] [Fintype R]
    [Nonempty R] [DecidableEq V] [DecidableEq W] {G : Gadget (Fin 2) κ n n V R W}
    (f : V → V → V) (z o : V) (hl : f z o = z) (hr : f o z = z) (hoo : f o o = o) (hne : z ≠ o)
    {i j : Fin n} (hij : i ≠ j) (w : W) (hw : ∀ x r, G.wire w x r = f (x 0 i) (x 1 j)) :
    ¬ IsPINI G 1 := by
  intro h
  obtain ⟨B, hB, hsim⟩ := h {w} ∅ (by simp)
  have key (m : Fin n) (hm : m ∉ B)
      (hv : f (if i = m then z else o) (if j = m then z else o) = z) : False := by
    have hx : AgreeOn (fun _ : Fin 2 => ∅ ∪ B) (fun _ _ => o)
        (fun _ l => if l = m then z else o) := by
      intro _ l hl
      have : l ≠ m := fun e => hm (by simpa [e] using hl)
      simp [this]
    obtain ⟨r, hr⟩ := exists_rand_of_simulatable hsim hx (Classical.arbitrary R)
    have e := hr w (by simp)
    rw [hw, hw, hv, hoo] at e
    exact hne e
  rcases not_mem_or_of_card_le_one hB hij with hm | hm
  · exact key i hm (by simp [hij.symm, hl])
  · exact key j hm (by simp [hij, hr])

/-- With at least two shares, some ISW wire carries the bitwise product of `a 0` and `b 1`. -/
private theorem iswMul_cross_wire (m k : ℕ) :
    ∃ w, ∀ x ρ, ((iswMul (m + 2) k).toGadget (wordInterp k)).wire w x ρ =
      x 0 0 &&& x 1 1 := by
  let n := m + 2
  let r := n * (n - 1) / 2
  let s := BuildState.empty (wordSignature k) (2 * n + r)
  have hcnt := ISW.pairs_count n
  have hlen : (iswPairs n).length = r := by omega
  have hall : ∀ p ∈ iswPairs n, p.1 < p.2 ∧ p.2 < n := fun ⟨_, _⟩ h => ISW.mem_pairs.mp h
  obtain ⟨table, u, eu, hu, hp⟩ := ISW.run_pairs s (iswPairs n) hall
    (by simp [s, BuildState.empty, hlen])
  obtain ⟨e, he⟩ := ISW.entries u table hp
  obtain ⟨ys, t, et, ht, _⟩ := ISW.run_rows u table e he
  have eb : (iswMulBody n k).run' = ([ys], t) := by
    have len : (shareIds n 0).length = n := by simp [shareIds]
    change iswMulBody n k s = _
    simp only [iswMulBody, iswMulM, BuildM.bind_apply, BuildM.pure_apply, len, eu, et]
  obtain ⟨rest, hrest⟩ : ∃ rest, iswPairs n = (0, 1) :: rest := by
    simp [n, iswPairs, List.range_succ_eq_map]
  obtain ⟨a, ha, hv⟩ : ∃ a, a < 2 * n + r + u.size ∧
      ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k),
        Word.valAt u (Word.inputs x ρ) a = x 0 0 &&& x 1 1 := by
    rw [hrest] at eu hall hlen
    rw [List.length_cons] at hlen
    obtain ⟨s₀, e₀, h₀⟩ := Word.run_rand s (randId 2 n 0)
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s₀ (ISW.valid_share s₀ 0 0) (ISW.valid_share s₀ 1 1)
    have hr : randId 2 n 0 + s.nextRand < 2 * n + r + s₁.size := by
      change 2 * n + 0 < _
      omega
    obtain ⟨s₂, e₂, h₂, _⟩ := Word.run_xor s₁ hr h₁.last
    obtain ⟨s₃, e₃, h₃, _⟩ := Word.run_and s₂ (ISW.valid_share s₂ 0 1) (ISW.valid_share s₂ 1 0)
    obtain ⟨s₄, e₄, h₄, _⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have step := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
    obtain ⟨table', t', et', ht', _⟩ := ISW.run_pairs s₄ rest
      (fun p hp' => hall p (by simp [hp'])) (by
        rw [step.rand]
        change 0 + _ + _ ≤ _
        omega)
    have eai := ISW.get_share s 0 (0 : Fin n)
    have eaj := ISW.get_share s 0 (1 : Fin n)
    have ebi := ISW.get_share s 1 (0 : Fin n)
    have ebj := ISW.get_share s 1 (1 : Fin n)
    have hu' : u = t' := by
      simp only [Fin.val_zero, Fin.val_one] at eai eaj ebi ebj e₁ e₂ e₃
      simp only [iswPairsM, BuildM.bind_apply, BuildM.pure_apply, eai, eaj, ebi, ebj,
        e₀, e₁, e₂, e₃, e₄, et'] at eu
      exact (congrArg Prod.snd eu).symm
    subst hu'
    have keep := ((h₂.trans h₃).trans h₄).trans ht'
    refine ⟨_, keep.valid h₁.last, fun x ρ => ?_⟩
    rw [keep.old _ _ h₁.last, v₁, Word.valAt_share, Word.valAt_share]
  refine ⟨resolve (2 * n + r) (iswMulBody n k).run'.2.size a, fun x ρ => ?_⟩
  refine (Word.wire_val (o := n) (iswMulBody n k) x ρ a).trans ?_
  rw [eb]
  exact (ht.old _ _ ha).trans (hv x ρ)

/-- With at least two shares and positive width, ISW multiplication fails PINI at order one. -/
theorem iswMul_not_isPINI (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsPINI ((iswMul n k).toGadget (wordInterp k)) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w, hw⟩ := iswMul_cross_wire m k
  refine not_isPINI_of_cross (· &&& ·) 0 (BitVec.allOnes k) (by simp) (by simp) (by simp) ?_
    (i := 0) (j := 1) (by simp) w hw
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp at h
  omega

/-! ### The first-order AND gadget with domain-oriented masking -/

/-- The program of the first-order AND gadget with domain-oriented masking. -/
def domAndBody : BuildM boolSignature (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← Bit.and a₀ b₀
  let p₀₁ ← Bit.and a₀ b₁
  let p₁₀ ← Bit.and a₁ b₀
  let p₁₁ ← Bit.and a₁ b₁
  let q₀₁ ← Bit.xor p₀₁ z
  let q₁₀ ← Bit.xor p₁₀ z
  let c₀ ← Bit.xor p₀₀ q₀₁
  let c₁ ← Bit.xor p₁₁ q₁₀
  pure [[c₀, c₁]]

/-- The first-order AND gadget with domain-oriented masking. -/
def domAnd : MaskedCircuit boolSignature (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 1 domAndBody

theorem domAnd_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 domAndBody = true := by
  rfl

theorem domAnd_size : domAnd.size = 8 := by
  rfl

theorem domAnd_andCount : domAnd.andCount = 4 := by
  rfl

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem domAnd_implements :
    Implements (domAnd.toGadget boolInterp) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  have correct : ∀ a b c d z : Bool,
      (((a && c) ^^ ((a && d) ^^ z)) ^^ (((b && d) ^^ ((b && c) ^^ z)) ^^ false)) =
        ((a ^^ (b ^^ false)) && (c ^^ (d ^^ false))) := by decide
  exact correct (x 0 0) (x 0 1) (x 1 0) (x 1 1) (r (0 : Fin 1))

private theorem domAnd_local (i j : Fin 2) (f : Bool → Bool → Bool) :
    ∃ S : Fin 2 → Finset (Fin 2), (∀ l, (S l).card ≤ 1) ∧
      Simulatable (fun x (_ : Fin 1 → Bool) => f (x 0 i) (x 1 j)) S := by
  refine ⟨fun l => {if l = 0 then i else j}, by simp, simulatable_of_pointwise ?_⟩
  intro x x' hx r
  rw [hx 0 i (by simp), hx 1 j (by simp)]

private theorem domAnd_masked (f : (Fin 2 → Fin 2 → Bool) → Bool) :
    Simulatable (fun x (r : Fin 1 → Bool) => f x ^^ r 0) (fun _ => ∅) := by
  apply simulatable_empty_of_isUniform
  intro x
  apply isUniform_of_bijective
  constructor
  · intro r r' he
    funext i
    rw [Subsingleton.elim i 0]
    cases h : f x <;> simpa [h] using he
  · intro b
    exact ⟨fun _ => f x ^^ b, by cases f x <;> simp⟩

private theorem domAnd_output_sim (j : Fin 2) :
    Simulatable ((domAnd.toGadget boolInterp).wire (domAnd.out 0 j)) (fun _ => ∅) := by
  fin_cases j
  · have h := domAnd_masked (fun x => (x 0 0 && x 1 0) ^^ (x 0 0 && x 1 1))
    simp only [Bool.xor_assoc] at h
    exact h
  · have h := domAnd_masked (fun x => (x 0 1 && x 1 1) ^^ (x 0 1 && x 1 0))
    simp only [Bool.xor_assoc] at h
    exact h

/-- The gadget is SNI for the order one. -/
theorem domAnd_isSNI : IsSNI (domAnd.toGadget boolInterp) 1 := by
  apply isSNI_one_of_wire
  · rintro (_ | (i | j))
    · exact domAnd_local 0 0 (fun _ _ => false)
    · change Fin 5 at i
      fin_cases i
      · exact domAnd_local 0 0 (fun a _ => a)
      · exact domAnd_local 1 0 (fun a _ => a)
      · exact domAnd_local 0 0 (fun _ b => b)
      · exact domAnd_local 0 1 (fun _ b => b)
      · exact ⟨fun _ => ∅, by simp, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
    · change Fin 8 at j
      fin_cases j
      · exact domAnd_local 0 0 and
      · exact domAnd_local 0 1 and
      · exact domAnd_local 1 0 and
      · exact domAnd_local 1 1 and
      · exact ⟨fun _ => ∅, by simp, domAnd_masked (fun x => x 0 0 && x 1 1)⟩
      · exact ⟨fun _ => ∅, by simp, domAnd_masked (fun x => x 0 1 && x 1 0)⟩
      · exact ⟨fun _ => ∅, by simp, domAnd_output_sim 0⟩
      · exact ⟨fun _ => ∅, by simp, domAnd_output_sim 1⟩
  · intro i j
    rw [Subsingleton.elim i 0]
    exact domAnd_output_sim j

/-- The gadget is first-order probing secure. -/
theorem domAnd_isProbingSecure : IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) 1 := by
  exact domAnd_isSNI.isProbingSecure (boolEncoding_isPrivate 1)

/-- The two-share Boolean gadget fails PINI at order one. -/
theorem domAnd_not_isPINI : ¬ IsPINI (domAnd.toGadget boolInterp) 1 := by
  exact not_isPINI_of_cross and false true rfl rfl rfl (by decide) (i := 0) (j := 1) (by decide)
    (some (.gate (1 : Fin 8))) (fun _ _ => rfl)

end Masking
