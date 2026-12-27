/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Program
public import Masking.Gadgets.Coron17.Execution

/-!
# The ISW multiplication as a part of a larger circuit

The file `Masking.Gadgets.Mult` has the lemmas for the circuit `Masking.iswMul`. There, the
inputs of the program are the input shares of the circuit. The secure addition calls the program
`Masking.iswMulM` on wires of other gates. This file has the lemmas for this case.

`Masking.CGV.run_isw` is the main statement. It gives the output wires, the cost, the value of
each output share, and a description of each new gate. The description uses the type `Masking.ISW.Tag`.

The proofs follow the proofs of `Masking.Gadgets.Mult`.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k N base n : ℕ}

/-! ### The values in the multiplication -/

/-- The two input sharings of the multiplication. -/
def pair (s : Word.State k N) (as bs : List WireId) (x : Words N k) : ISW.Shares n k :=
  fun u i => if u = 0 then BCZ.read s as x i else BCZ.read s bs x i

/-- The random value of the pair `(i, j)`. -/
def pairMask (base : ℕ) (s : Word.State k N) (ps : List (ℕ × ℕ)) (x : Words N k) (i j : ℕ) :
    BitVec k :=
  valAt s x (base + s.nextRand + ps.idxOf (i, j))

/-- The value of a gate for a pair of indices. -/
def maskVal (X : ISW.Shares n k) (M : ℕ → ℕ → BitVec k) (i j : Fin n) : ISW.Mode → BitVec k
  | .raw => M i j
  | .partialSum => M i j ^^^ (X 0 i &&& X 1 j)
  | .full => M i j ^^^ (X 0 i &&& X 1 j) ^^^ (X 0 j &&& X 1 i)

/-- The value of the entry `(i, j)` of the matrix. Output share `i` is the XOR of row `i`. -/
def entry (X : ISW.Shares n k) (M : ℕ → ℕ → BitVec k) (i j : Fin n) : BitVec k :=
  if i = j then X 0 i &&& X 1 i
  else if i < j then M i j else maskVal X M j i .full

/-- Two executions agree on the data that a tag describes. -/
def Agree (X Y : ISW.Shares n k) (M M' : ℕ → ℕ → BitVec k) : ISW.Tag n → Prop
  | .row i => X 0 i = Y 0 i ∧ X 1 i = Y 1 i ∧ ∀ j, entry X M i j = entry Y M' i j
  | .product i j => X 0 i &&& X 1 j = Y 0 i &&& Y 1 j
  | .masked i j m => i < j → maskVal X M i j m = maskVal Y M' i j m

/-- The XOR of the output shares is the AND of the secrets. -/
theorem xorSum_entry (X : ISW.Shares n k) (M : ℕ → ℕ → BitVec k) :
    xorSum (fun i => xorSum (entry X M i)) = xorSum (X 0) &&& xorSum (X 1) := by
  apply ISW.xorSum_matrix
  · intro i
    simp [entry]
  · intro i j hij
    have h : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
    have hlt : i < j := hij
    simp only [entry, h, h.symm, hlt, not_lt_of_ge hlt.le, ↓reduceIte, maskVal]
    simp [← BitVec.xor_assoc]

/-! ### Execution of the pairs -/

variable {as bs : List WireId}

/-- The wire of a share in a valid list is valid. -/
theorem read_valid {s : Word.State k N} {xs : List WireId} (hx : Valid s xs) (hl : xs.length = n)
    (i : Fin n) : xs.getD i.val 0 < N + s.size := by
  have hi : i.val < xs.length := i.isLt.trans_eq hl.symm
  rw [← List.getElem_eq_getD (h := hi)]
  exact hx.get _ hi

/-- Read the wire of a share from a list. -/
theorem get_wire (s : Word.State k N) (xs : List WireId) (hl : xs.length = n) (i : Fin n) :
    getWire xs i.val s = (xs.getD i.val 0, s) := by
  have hi : i.val < xs.length := i.isLt.trans_eq hl.symm
  rw [BuildM.getWire_eq s xs i.val hi, List.getElem_eq_getD (h := hi)]

/-- A longer program does not change the values of the two input sharings. -/
theorem pair_keep {s t : Word.State k N} {g r d : ℕ} (h : Step s t g r d) (ha : Valid s as)
    (hb : Valid s bs) (la : as.length = n) (lb : bs.length = n) (x : Words N k) :
    (pair t as bs x : ISW.Shares n k) = pair s as bs x := by
  funext u i
  unfold pair BCZ.read
  split
  · exact h.old _ _ (read_valid ha la i)
  · exact h.old _ _ (read_valid hb lb i)

/-- The two table entries of a pair and their values. -/
structure PairValues (s t : Word.State k N) (as bs : List WireId) (table : ISW.Table)
    (M : Words N k → ℕ → ℕ → BitVec k) (i j : Fin n) (a b : WireId) : Prop where
  left : table.lookup (i.val, j.val) = some a
  right : table.lookup (j.val, i.val) = some b
  left_valid : a < N + t.size
  right_valid : b < N + t.size
  left_val : ∀ x, valAt t x a = M x i j
  right_val : ∀ x, valAt t x b = maskVal (pair s as bs x) (M x) i j .full

/-- The value of a gate for the pair `(i, j)`: one of the two products, or a masked value. -/
def PairGate (s t : Word.State k N) (as bs : List WireId) (M : Words N k → ℕ → ℕ → BitVec k)
    (i j : Fin n) (g : WireId) : Prop :=
  (∀ x, valAt t x g = pair s as bs x 0 i &&& pair s as bs x 1 j) ∨
  (∀ x, valAt t x g = pair s as bs x 0 j &&& pair s as bs x 1 i) ∨
  ∃ m, ∀ x, valAt t x g = maskVal (pair s as bs x) (M x) i j m

private theorem four_cases {a b g : ℕ} (h : a + b ≤ g) (h' : g < a + (b + 1 + 1 + 1 + 1)) :
    g = a + b ∨ g = a + (b + 1) ∨ g = a + (b + 1 + 1) ∨ g = a + (b + 1 + 1 + 1) := by
  omega

/-- Run the program for a list of pairs. -/
theorem run_pairs (s : Word.State k N) (ps : List (ℕ × ℕ)) (ha : Valid s as) (hb : Valid s bs)
    (la : as.length = n) (lb : bs.length = n) (hp : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n)
    (hd : ps.Nodup) (hr : base + s.nextRand + ps.length ≤ N) :
    ∃ table t, iswPairsM base as bs ps s = (table, t) ∧
      Step s t (4 * ps.length) ps.length (2 * ps.length) ∧
      (∀ i j : Fin n, (i.val, j.val) ∈ ps →
        ∃ a b, PairValues s t as bs table (pairMask base s ps) i j a b) ∧
      ∀ g, N + s.size ≤ g → g < N + t.size → ∃ i j : Fin n, (i.val, j.val) ∈ ps ∧
        PairGate s t as bs (pairMask base s ps) i j g := by
  induction ps generalizing s with
  | nil =>
    exact ⟨[], s, rfl, by simpa using Step.refl s, by simp,
      fun _ h h' => (Nat.not_lt_of_ge h h').elim⟩
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    have h := hp (i,j) (by simp)
    change i < j ∧ j < n at h
    rw [List.length_cons] at hr
    have hnot : (i, j) ∉ ps := (List.nodup_cons.mp hd).1
    let u : Fin n := ⟨i, h.1.trans h.2⟩
    let v : Fin n := ⟨j, h.2⟩
    let a := base + s.nextRand
    obtain ⟨s₀, e₀, h₀⟩ := run_rand s base
    have va₀ := h₀.keep ha
    have vb₀ := h₀.keep hb
    obtain ⟨s₁, e₁, h₁, v₁⟩ := run_and s₀ (read_valid va₀ la u) (read_valid vb₀ lb v)
    have k₁ := h₀.trans h₁
    have ha₀ : a < N + s.size := by
      change base + s.nextRand < N + s.size
      omega
    have ha₁ : a < N + s₁.size := k₁.valid ha₀
    obtain ⟨s₂, e₂, h₂, v₂⟩ := run_xor s₁ ha₁ h₁.last
    have k₂ := k₁.trans h₂
    obtain ⟨s₃, e₃, h₃, v₃⟩ := run_and s₂ (read_valid (k₂.keep ha) la v)
      (read_valid (k₂.keep hb) lb u)
    have k₃ := k₂.trans h₃
    obtain ⟨s₄, e₄, h₄, v₄⟩ := run_xor s₃ (h₃.valid h₂.last) h₃.last
    have k₄ := k₃.trans h₄
    obtain ⟨table, t, et, ht, val, tag⟩ := ih s₄ (k₄.keep ha) (k₄.keep hb)
      (fun p hp' => hp p (by simp [hp'])) (List.nodup_cons.mp hd).2 (by rw [k₄.rand]; omega)
    -- The values of the new gates.
    let M := pairMask base s ((i, j) :: ps)
    let X (x : Words N k) : ISW.Shares n k := pair s as bs x
    have mask_head (x : Words N k) : M x i j = valAt s x a := by
      simp only [M, pairMask, List.idxOf_cons_self, Nat.add_zero, a]
    have mask_tail (x : Words N k) (l m : ℕ) (hl : (l, m) ∈ ps) :
        pairMask base s₄ ps x l m = M x l m := by
      have hne : (i, j) ≠ (l, m) := fun he => hnot (he ▸ hl)
      have hi := List.idxOf_lt_length_of_mem hl
      simp only [M, pairMask]
      rw [List.idxOf_cons_ne _ hne, k₄.rand,
        show base + (s.nextRand + (0 + 0 + 0 + 0 + 1)) + ps.idxOf (l, m) =
          base + s.nextRand + (ps.idxOf (l, m) + 1) by omega]
      exact k₄.old _ _ (by omega)
    have w₀ (x) : valAt s₁ x a = M x i j := (k₁.old _ _ ha₀).trans (mask_head x).symm
    have w₁ (x) : valAt s₁ x (N + s₀.size) = X x 0 u &&& X x 1 v := by
      rw [v₁, h₀.old _ _ (read_valid ha la u), h₀.old _ _ (read_valid hb lb v)]
      rfl
    have w₂ (x) : valAt s₂ x (N + s₁.size) = maskVal (X x) (M x) u v .partialSum := by
      rw [v₂, w₀, w₁]
      rfl
    have w₃ (x) : valAt s₃ x (N + s₂.size) = X x 0 v &&& X x 1 u := by
      rw [v₃, k₂.old _ _ (read_valid ha la v), k₂.old _ _ (read_valid hb lb u)]
      rfl
    have w₄ (x) : valAt s₄ x (N + s₃.size) = maskVal (X x) (M x) u v .full := by
      rw [v₄, w₃, h₃.old _ _ h₂.last, w₂]
      rfl
    have keepX (x : Words N k) : (pair s₄ as bs x : ISW.Shares n k) = X x :=
      pair_keep k₄ ha hb la lb x
    let b := N + s₃.size
    refine ⟨((i,j),a) :: ((j,i),b) :: table, t, ?_, ?_, ?_, ?_⟩
    · rw [iswPairsM]
      exact (bind_run (get_wire s as la u)).trans ((bind_run (get_wire s as la v)).trans
        ((bind_run (get_wire s bs lb u)).trans ((bind_run (get_wire s bs lb v)).trans
          ((bind_run e₀).trans ((bind_run e₁).trans ((bind_run e₂).trans ((bind_run e₃).trans
            ((bind_run e₄).trans (bind_run et)))))))))
    · exact (k₄.trans ht).cast (by simp [Nat.mul_succ, Nat.add_comm]) (by simp [Nat.add_comm])
        (by simp [Nat.mul_succ, Nat.add_comm])
    · intro l m hl
      have hlt : l.val < m.val := (hp _ hl).1
      have hrev : (l.val, m.val) ≠ (j, i) := by simp; omega
      have hrev' : (m.val, l.val) ≠ (i, j) := by simp; omega
      by_cases he : (l.val,m.val) = (i,j)
      · have he₁ : l = u := Fin.ext (congrArg Prod.fst he)
        have he₂ : m = v := Fin.ext (congrArg Prod.snd he)
        subst l m
        refine ⟨a, b, List.lookup_cons_self, ?_, (k₄.trans ht).valid ha₀, ht.valid h₄.last,
          fun x => ((k₄.trans ht).old _ _ ha₀).trans (mask_head x).symm,
          fun x => (ht.old _ _ h₄.last).trans (w₄ x)⟩
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hrev']
        exact List.lookup_cons_self
      · have he' : (m.val, l.val) ≠ (j, i) := fun h' => he (congrArg Prod.swap h')
        have hl' := (List.mem_cons.mp hl).resolve_left he
        obtain ⟨c, d, hc⟩ := val l m hl'
        refine ⟨c, d, ?_, ?_, hc.left_valid, hc.right_valid,
          fun x => (hc.left_val x).trans (mask_tail x _ _ hl'), fun x => ?_⟩
        · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hrev]
            using hc.left
        · simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr he',
            beq_eq_false_iff_ne.mpr hrev'] using hc.right
        · rw [hc.right_val, keepX]
          simp only [maskVal, mask_tail x _ _ hl']
          rfl
    · intro g hg hg'
      by_cases late : N + s₄.size ≤ g
      · obtain ⟨l, m, hl, hc⟩ := tag g late hg'
        refine ⟨l, m, List.mem_cons_of_mem _ hl, ?_⟩
        rcases hc with hc | hc | ⟨mode, hc⟩
        · exact Or.inl fun x => by rw [hc, keepX]
        · exact Or.inr (Or.inl fun x => by rw [hc, keepX])
        · refine Or.inr (Or.inr ⟨mode, fun x => ?_⟩)
          rw [hc, keepX]
          cases mode <;> simp only [maskVal, mask_tail x _ _ hl] <;> rfl
      · refine ⟨u, v, List.mem_cons_self, ?_⟩
        have z₁ := h₁.size
        have z₂ := h₂.size
        have z₃ := h₃.size
        have z₄ := h₄.size
        have z₀ : s₀.size = s.size := h₀.size
        have cases : g = N + s₀.size ∨ g = N + s₁.size ∨ g = N + s₂.size ∨ g = N + s₃.size := by
          have h₅ : g < N + s₄.size := Nat.lt_of_not_le late
          rw [z₄, z₃, z₂, z₁, z₀] at h₅
          rw [z₃, z₂, z₁, z₀]
          clear * - h₅ hg
          exact four_cases hg h₅
        rcases cases with rfl | rfl | rfl | rfl
        · exact Or.inl fun x => (((((h₂.trans h₃).trans h₄).trans ht).old _ _ h₁.last)).trans (w₁ x)
        · exact Or.inr (Or.inr ⟨.partialSum, fun x =>
            (((h₃.trans h₄).trans ht).old _ _ h₂.last).trans (w₂ x)⟩)
        · exact Or.inr (Or.inl fun x => ((h₄.trans ht).old _ _ h₃.last).trans (w₃ x))
        · exact Or.inr (Or.inr ⟨.full, fun x => (ht.old _ _ h₄.last).trans (w₄ x)⟩)

/-! ### Maps and folds with a description of the gates -/

/-- A map of independent calls. The relation `W a` describes the data that determines the gates
of the call for `a`. -/
theorem run_mapGates {α : Type} (s : Word.State k N) (xs : List α)
    (f : α → BuildM (wordSignature k) N WireId) (g d : ℕ) (v : Words N k → α → BitVec k)
    (W : α → Words N k → Words N k → Prop)
    (hf : ∀ a ∈ xs, ∀ (u : Word.State k N) i j, Step s u i 0 j →
      ∃ b t, f a u = (b,t) ∧ Step u t g 0 d ∧ b < N + t.size ∧ (∀ x, valAt t x b = v x a) ∧
        ∀ w, N + u.size ≤ w → w < N + t.size → ∀ x y, W a x y → valAt t x w = valAt t y w) :
    ∃ ys t, xs.mapM f s = (ys,t) ∧ Step s t (xs.length * g) 0 (xs.length * d) ∧
      Valid t ys ∧ ys.length = xs.length ∧ (∀ x, ys.map (valAt t x) = xs.map (v x)) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size →
        ∃ a ∈ xs, ∀ x y, W a x y → valAt t x w = valAt t y w := by
  induction xs generalizing s with
  | nil =>
    exact ⟨[], s, rfl, by simpa using Step.refl s, by simp [Valid], rfl, fun x => rfl,
      fun _ h h' => (Nat.not_lt_of_ge h h').elim⟩
  | cons a xs ih =>
    obtain ⟨b, u, eu, hu, hb, vb, wb⟩ := hf a (by simp) s 0 0 (.refl _)
    obtain ⟨ys, t, et, ht, hy, len, vy, wy⟩ :=
      ih u (fun a ha w i j hw => hf a (by simp [ha]) w _ _ (hu.trans hw))
    refine ⟨b :: ys, t, ?_, ?_, ?_, by simp [len], fun x => ?_, fun w hw hw' => ?_⟩
    · rw [List.mapM_cons]
      exact (bind_run eu).trans (bind_run et)
    · exact (hu.trans ht).cast (by simp [Nat.succ_mul, Nat.add_comm]) rfl
        (by simp [Nat.succ_mul, Nat.add_comm])
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ht.valid hb
      · exact hy j hj
    · simp only [List.map_cons, ht.old x b hb, vb, vy]
    · by_cases early : w < N + u.size
      · refine ⟨a, by simp, fun x y hxy => ?_⟩
        rw [ht.old _ _ early, ht.old _ _ early]
        exact wb w hw early x y hxy
      · obtain ⟨c, hc, h⟩ := wy w (Nat.le_of_not_lt early) hw'
        exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- The XOR of a list of wires. The values of the old wires determine each new gate. -/
theorem run_foldGates (s : Word.State k N) (c : WireId) (rs : List WireId)
    (hc : c < N + s.size) (hr : Valid s rs) :
    ∃ a t, rs.foldlM (fun z b => Word.xor z b) c s = (a,t) ∧ Step s t rs.length 0 0 ∧
      a < N + t.size ∧
      (∀ x, valAt t x a = valAt s x c ^^^ (rs.map (valAt s x)).foldr (· ^^^ ·) 0) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∀ x y, valAt s x c = valAt s y c →
        (∀ b ∈ rs, valAt s x b = valAt s y b) → valAt t x w = valAt t y w := by
  induction rs generalizing c s with
  | nil =>
    exact ⟨c, s, rfl, Step.refl _, hc, by simp, fun _ h h' => (Nat.not_lt_of_ge h h').elim⟩
  | cons b rs ih =>
    have hb := hr b (by simp)
    have hrest : Valid s rs := fun a ha => hr a (by simp [ha])
    obtain ⟨u, eu, hu, vu⟩ := run_xor s hc hb
    obtain ⟨a, t, et, ht, ha, vt, wt⟩ := ih u _ hu.last (hu.keep hrest)
    refine ⟨a, t, ?_, (hu.trans ht).cast (by simp [Nat.add_comm]) rfl rfl, ha, fun x => ?_,
      fun w hw hw' x y hxy hb' => ?_⟩
    · rw [List.foldlM_cons]
      exact (bind_run eu).trans et
    · rw [vt, vu, hu.map hrest, List.map_cons, List.foldr_cons, BitVec.xor_assoc]
    · have hn : valAt u x (N + s.size) = valAt u y (N + s.size) := by
        rw [vu, vu, hxy, hb' b (by simp)]
      by_cases early : w < N + u.size
      · have e : w = N + s.size := by
          rw [hu.size] at early
          exact Nat.le_antisymm (Nat.le_of_lt_succ early) hw
        rw [ht.old _ _ early, ht.old _ _ early, e]
        exact hn
      · refine wt w (Nat.le_of_not_lt early) hw' x y hn fun c hc' => ?_
        rw [hu.old _ _ (hrest c hc'), hu.old _ _ (hrest c hc')]
        exact hb' c (List.mem_cons_of_mem _ hc')

/-! ### The complete multiplication -/

/-- Each pair of indices occurs one time. -/
theorem pairs_nodup (n : ℕ) : (iswPairs n).Nodup := by
  unfold iswPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp fun {a b} hab => ?_
    intro p hp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, h⟩ := List.mem_map.mp hq
    exact hab (Prod.mk.inj h).1.symm

/-- The number of pairs of indices. -/
theorem pairs_length (n : ℕ) : (iswPairs n).length = n * (n - 1) / 2 := by
  have h := ISW.pairs_count n
  omega

/-- Run the ISW multiplication of two lists of `n` wires. -/
theorem run_isw (s : Word.State k N) (ha : Valid s as) (hb : Valid s bs) (la : as.length = n)
    (lb : bs.length = n) (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, iswMulM base as bs s = (ys, t) ∧
      Step s t (iswGates n) (n * (n - 1) / 2) (n * n) ∧ Valid t ys ∧ ys.length = n ∧
      (∀ x (i : Fin n), BCZ.read t ys x i =
        xorSum (entry (pair s as bs x) (pairMask base s (iswPairs n) x) i)) ∧
      ∀ g, N + s.size ≤ g → g < N + t.size → ∃ tag : ISW.Tag n, ∀ x y,
        Agree (pair s as bs x) (pair s as bs y) (pairMask base s (iswPairs n) x)
          (pairMask base s (iswPairs n) y) tag → valAt t x g = valAt t y g := by
  have hlen := pairs_length n
  obtain ⟨table, u, eu, hu, val, tag⟩ := run_pairs (base := base) s (iswPairs n) ha hb la lb
    (fun ⟨_, _⟩ h => ISW.mem_pairs.mp h) (pairs_nodup n) (by rw [hlen]; exact hr)
  let M := pairMask base s (iswPairs n)
  let X (x : Words N k) : ISW.Shares n k := pair s as bs x
  have ex (i j : ℕ) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
      ∃ w, table.lookup (i,j) = some w ∧ w < N + u.size ∧
        ∀ x, valAt u x w = entry (X x) (M x) ⟨i, hi⟩ ⟨j, hj⟩ := by
    have hne' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, _, hv⟩ := val ⟨i,hi⟩ ⟨j,hj⟩ (ISW.mem_pairs.mpr ⟨h,hj⟩)
      refine ⟨a, hv.left, hv.left_valid, fun x => ?_⟩
      have hlt : (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ := h
      rw [hv.left_val, entry, ite_eq_right hne', ite_eq_left hlt]
    · obtain ⟨_, b, hv⟩ := val ⟨j,hj⟩ ⟨i,hi⟩ (ISW.mem_pairs.mpr ⟨h,hi⟩)
      refine ⟨b, hv.right, hv.right_valid, fun x => ?_⟩
      have hlt : ¬ (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ := Nat.not_lt_of_gt h
      rw [hv.right_val, entry, ite_eq_right hne', ite_eq_right hlt]
  choose! e he using ex
  let row := fun i => do
    let ai ← getWire (σ := wordSignature k) (inputCount := N) as i
    let bi ← getWire bs i
    let c ← Word.and ai bi
    let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
    rs.foldlM (fun c r => Word.xor c r) c
  let v (x : Words N k) (i : ℕ) : BitVec k :=
    if h : i < n then xorSum (entry (X x) (M x) ⟨i, h⟩) else 0
  let W (i : ℕ) (x y : Words N k) : Prop :=
    ∀ h : i < n, Agree (X x) (X y) (M x) (M y) (.row ⟨i, h⟩)
  have rows : ∀ i ∈ List.range n, ∀ q g d, Step u q g 0 d →
      ∃ b t, row i q = (b, t) ∧ Step q t n 0 1 ∧ b < N + t.size ∧ (∀ x, valAt t x b = v x i) ∧
        ∀ w, N + q.size ≤ w → w < N + t.size → ∀ x y, W i x y → valAt t x w = valAt t y w := by
    intro i hi q g d hq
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
    have hvalid : Valid u (l.map (e i)) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact (he i j hin (valid j hj).1 (valid j hj).2).2.1
    let a : Fin n := ⟨i, hin⟩
    have huq := hu.trans hq
    obtain ⟨z, ez, hz, vz⟩ := run_and q (read_valid (huq.keep ha) la a)
      (read_valid (huq.keep hb) lb a)
    have keep := hq.trans hz
    obtain ⟨b, t, et, ht, hb', vt, wt⟩ := run_foldGates z _ _ hz.last (keep.keep hvalid)
    have vz' (x) : valAt z x (N + q.size) = X x 0 a &&& X x 1 a := by
      rw [vz, huq.old _ _ (read_valid ha la a), huq.old _ _ (read_valid hb lb a)]
      rfl
    have ve (x) (j) (hj : j ∈ l) : valAt z x (e i j) =
        entry (X x) (M x) a ⟨j, (valid j hj).1⟩ := by
      have h := he i j hin (valid j hj).1 (valid j hj).2
      rw [keep.old _ _ h.2.1]
      exact h.2.2 x
    refine ⟨b, t, ?_, (hz.trans ht).cast (by rw [List.length_map, len]; omega) rfl rfl,
      hb', fun x => ?_, fun w hw hw' x y hxy => ?_⟩
    · refine (bind_run (get_wire q as la a)).trans ((bind_run (get_wire q bs lb a)).trans
        ((bind_run ez).trans ?_))
      change (l.filterMap fun j => table.lookup (i, j)).foldlM (fun c r => Word.xor c r) _ z = _
      rw [hlook, et]
    · let f (j : ℕ) : BitVec k := if h : j < n then entry (X x) (M x) a ⟨j, h⟩ else 0
      have hf : entry (X x) (M x) a = fun j : Fin n => f j.val := by
        funext j
        simp only [f, j.isLt, ↓reduceDIte]
      have hfi : f i = X x 0 a &&& X x 1 a := by
        simp only [f, hin, ↓reduceDIte]
        exact ite_eq_left rfl
      have hm : (l.map (e i)).map (valAt z x) = l.map f := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        refine (ve x j hj).trans ?_
        simp only [f, (valid j hj).1, ↓reduceDIte]
      simp only [v, hin, ↓reduceDIte]
      rw [vt, vz', hm, hf, ISW.xor_row f i hin, hfi]
    · have h := hxy hin
      have hn : valAt z x (N + q.size) = valAt z y (N + q.size) := by
        rw [vz', vz', h.1, h.2.1]
      by_cases early : w < N + z.size
      · have ew : w = N + q.size := by
          rw [hz.size] at early
          exact Nat.le_antisymm (Nat.le_of_lt_succ early) hw
        rw [ht.old _ _ early, ht.old _ _ early, ew]
        exact hn
      · refine wt w (Nat.le_of_not_lt early) hw' x y hn fun c hc => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        rw [ve x j hj, ve y j hj]
        exact h.2.2 _
  obtain ⟨ys, t, et, ht, hy, ly, vy, wy⟩ := run_mapGates u (List.range n) row n 1 v W rows
  have ly' : ys.length = n := by simpa using ly
  refine ⟨ys, t, ?_, (hu.trans ht).cast (by simp [iswGates, hlen]) (by simp [hlen]) ?_, hy, ly',
    fun x i => ?_, fun g hg hg' => ?_⟩
  · rw [iswMulM, la]
    exact (bind_run eu).trans et
  · rw [List.length_range, Nat.mul_one]
    exact ISW.pairs_square n
  · have h := congrArg (fun l => l[i.val]?) (vy x)
    have hi : i.val < ys.length := i.isLt.trans_eq ly'.symm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_range i.isLt, v, i.isLt, ↓reduceDIte, Fin.eta, Option.some.injEq] at h
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := hi)]
    exact h
  · by_cases early : g < N + u.size
    · obtain ⟨i, j, hij, hc⟩ := tag g hg early
      rcases hc with hc | hc | ⟨m, hc⟩
      · refine ⟨.product i j, fun x y h => ?_⟩
        rw [ht.old _ _ early, ht.old _ _ early, hc, hc]
        exact h
      · refine ⟨.product j i, fun x y h => ?_⟩
        rw [ht.old _ _ early, ht.old _ _ early, hc, hc]
        exact h
      · refine ⟨.masked i j m, fun x y h => ?_⟩
        rw [ht.old _ _ early, ht.old _ _ early, hc, hc]
        exact h (ISW.mem_pairs.mp hij).1
    · obtain ⟨i, hi, h⟩ := wy g (Nat.le_of_not_lt early) hg'
      exact ⟨.row ⟨i, List.mem_range.mp hi⟩, fun x y hxy => h x y fun _ => hxy⟩

end Masking.CGV
