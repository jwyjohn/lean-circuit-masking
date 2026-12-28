/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Assembly

/-!
# Addition and refresh over `ZMod q`

The secret is the sum of the shares modulo `q` (`Masking.addEncoding`).

## Main definitions

* `Masking.modAdd n q`: the share-wise addition. It has `n` gates and no random value.
  For `q ≠ 0`, it is NI and PINI for each order. For `n ≥ 1` and `q ≥ 2`, it is not SNI for an
  order `t ≥ 1` (`Masking.modAdd_not_isSNI`).
* `Masking.modRefresh n q`: the refresh `RefreshADD` (Algorithm 8 of the reference) with
  `n * (n - 1)` gates and `n * (n - 1) / 2` random values. For `q ≠ 0`, it is `(n - 1)`-SNI.

## References

* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits MaskedMatrix

variable {q n : ℕ}

/-! ### The share-wise addition -/

/-- The program of the share-wise addition over `ZMod q`. -/
def modAddBody (n q : ℕ) : BuildM (modSignature q) (2 * n + 0) (List (List WireId)) := do
  let ys ← ModQ.tabulateM (fun j : Fin n => ModQ.add (shareId n 0 j) (shareId n 1 j))
    (List.finRange n)
  pure [List.ofFn ys]

/-- The share-wise addition of two arithmetic sharings modulo `q`. -/
def modAdd (n q : ℕ) : MaskedCircuit (modSignature q) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 0 (modAddBody n q)

namespace ModQ

/-- The kinds of wires of the share-wise addition. -/
inductive AddWire
  /-- The constant wire with the value zero. -/
  | zero
  /-- A share of an input. -/
  | share (u : Fin 2)
  /-- A share of the sum. -/
  | sum
  deriving DecidableEq

/-- The semantic gadget of the share-wise addition. Each wire has one share index. -/
def addSem (n q : ℕ) :
    Gadget (Fin 2) (Fin 1) n n (ZMod q) (Fin 0 → ZMod q) (AddWire × Fin n) where
  wire
    | (.zero, _), _, _ => 0
    | (.share u, j), x, _ => x u j
    | (.sum, j), x, _ => x 0 j + x 1 j
  out _ j := (.sum, j)

theorem addSem_isPINI (n q t : ℕ) [NeZero q] : IsPINI (addSem n q) t := by
  refine isPINI_of_index_local _ Prod.snd ?_ (fun _ _ => rfl) t
  rintro ⟨w, j⟩ x y h r
  cases w with
  | zero => rfl
  | share u => exact h u
  | sum => exact congrArg₂ (· + ·) (h 0) (h 1)

theorem run_modAdd (Φ : Fn q (2 * n + 0) → Prop)
    (hΦ : ∀ j : Fin n, Φ fun z => look z (shareId n 0 j) + look z (shareId n 1 j)) :
    ∃ ys t, (modAddBody n q).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t n 0 0 ∧
      ∀ j : Fin n, Has t (ys j) fun z => look z (shareId n 0 j) + look z (shareId n 1 j) := by
  have hb (u : Fin 2) (j : Fin n) : shareId n u j < 2 * n + 0 := shareId_lt 0 u j
  obtain ⟨ys, t, et, ht, hy⟩ := run_tabulate Φ
    (fun j : Fin n => add (shareId n 0 j) (shareId n 1 j)) _ 1 0 (List.finRange n)
    (BuildState.empty _ _) fun j u _ _ _ =>
      run_add Φ (has_input u (hb 0 j)) (has_input u (hb 1 j)) (hΦ j)
  refine ⟨ys, t, ?_, ht.cast (by simp) rfl (by simp), fun j => hy j (List.mem_finRange j)⟩
  simp only [BuildM.run', modAddBody, BuildM.bind_apply, BuildM.pure_apply, et]

theorem modAdd_refines (hn : 0 < n) :
    ((modAdd n q).toGadget (modInterp q)).Refines (addSem n q) (Equiv.refl _) := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_modAdd (Carried (addSem n q) (Equiv.refl _))
    fun j => ⟨(.sum, j), fun x ρ => congrArg₂ (· + ·) (look_share x ρ 0 j) (look_share x ρ 1 j)⟩
  refine refines_of_run et _ _ ⟨(.zero, ⟨0, hn⟩), fun _ _ => rfl⟩
    (ht.cov (covered_inputs (fun i j => ⟨(.share i, j), fun _ _ => rfl⟩) fun u => u.elim0))
    fun x ρ j => ?_
  rw [(hy j).val]
  exact congrArg₂ (· + ·) (look_share x ρ 0 j) (look_share x ρ 1 j)

end ModQ

theorem modAdd_buildOk (n q : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (modAddBody n q) = true := by
  obtain ⟨ys, t, et, ht, hy⟩ := ModQ.run_modAdd (n := n) (q := q) (fun _ => True) fun _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok ht.rand fun j => (hy j).lt

/-- The cost is `n` gates. -/
theorem modAdd_size (n q : ℕ) : (modAdd n q).size = n := by
  obtain ⟨ys, t, et, ht, _⟩ := ModQ.run_modAdd (n := n) (q := q) (fun _ => True) fun _ => trivial
  change (modAddBody n q).run'.2.size = n
  rw [et, ht.size]
  exact Nat.zero_add n

/-- Correctness: the gadget computes the sum of the secrets modulo `q`. -/
theorem modAdd_implements (n q : ℕ) :
    Implements ((modAdd n q).toGadget (modInterp q)) (addEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s _ => s 0 + s 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x r k
    simp [addEncoding]
  · refine (ModQ.modAdd_refines hn).implements fun x r k => ?_
    simp [addEncoding, ModQ.addSem, Finset.sum_add_distrib]

/-- The share-wise addition is PINI for each order. -/
theorem modAdd_isPINI (n q t : ℕ) [NeZero q] :
    IsPINI ((modAdd n q).toGadget (modInterp q)) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro P A _
    refine ⟨∅, Nat.zero_le _, simulatable_of_pointwise fun x y _ r => ?_⟩
    rw [show x = y from Subsingleton.elim _ _]
  · exact (ModQ.modAdd_refines hn).isPINI (ModQ.addSem_isPINI n q t)

/-- The share-wise addition is NI for each order. -/
theorem modAdd_isNI (n q t : ℕ) [NeZero q] :
    IsNI ((modAdd n q).toGadget (modInterp q)) t :=
  (modAdd_isPINI n q t).isNI

/-- The share-wise addition is not SNI for a positive order: one output share depends on one share
of each input. -/
theorem modAdd_not_isSNI (n q t : ℕ) [NeZero q] (hn : 1 ≤ n) (hq : 2 ≤ q) (ht : 1 ≤ t) :
    ¬ IsSNI ((modAdd n q).toGadget (modInterp q)) t := by
  intro h
  have : Fact (1 < q) := ⟨hq⟩
  let G := (modAdd n q).toGadget (modInterp q)
  let j : Fin n := ⟨0, hn⟩
  let x : Fin 2 → Fin n → ZMod q := fun u _ => if u = 0 then 1 else 0
  have hs : Simulatable (G.obs (G.outWires {(0, j)})) fun _ => ∅ :=
    h.simulatable_outputs {(0, j)} (by simpa using ht)
  have hx : AgreeOn (fun _ => ∅) (fun _ _ => 0) x := fun _ _ hj =>
    absurd hj (Finset.notMem_empty _)
  obtain ⟨e, he⟩ := (hs _ x hx).exists_equiv
  have h₁ : G.wire (G.out 0 j) x (e fun _ => 0) = G.wire (G.out 0 j) (fun _ _ => 0) fun _ => 0 :=
    congrFun (he fun _ => 0) ⟨G.out 0 j, by simp [Gadget.outWires]⟩
  have hout := (ModQ.modAdd_refines (q := q) hn).out 0 j
  have h₂ : (1 : ZMod q) + 0 = 0 + 0 := (hout x _).symm.trans (h₁.trans (hout _ _))
  simp at h₂

/-! ### The refresh -/

namespace ModQ

variable {N : ℕ}

/-- One step of the refresh: a new random value goes to share `i` with the sign plus and to
share `j` with the sign minus. -/
def refreshStepM (base : ℕ) (ys : Fin n → WireId) (p : Fin n × Fin n) :
    BuildM (modSignature q) N (Fin n → WireId) := do
  let r ← freshRand base
  let yi ← add (ys p.1) r
  let yj ← sub (ys p.2) r
  pure (Function.update (Function.update ys p.1 yi) p.2 yj)

/-- The refresh `RefreshADD` of a tuple of wires: one step for each pair `i < j`. -/
def refreshM (base : ℕ) (xs : Fin n → WireId) : BuildM (modSignature q) N (Fin n → WireId) :=
  (pairList n).foldlM (refreshStepM base) xs

/-- The matrix of the refresh: the shares are on the diagonal. -/
def diag (x : Fin n → ZMod q) (i j : Fin n) : ZMod q := if i = j then x i else 0

/-- The random value of a pair, when the first pair uses the circuit input `b`. -/
def rnd (b : ℕ) (z : Fin N → ZMod q) (i j : Fin n) : ZMod q := look z (b + pairIdx i j)

private theorem mem_step (T : Fin n → Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) (a b : Fin n) :
    b ∈ Function.update (Function.update T i (insert j (T i))) j (insert i (T j)) a ↔
      b ∈ T a ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  by_cases haj : a = j
  · subst haj
    rw [Function.update_self, Finset.mem_insert]
    have : ¬ a = i := fun h => hij h.symm
    tauto
  · rw [Function.update_of_ne haj]
    by_cases hai : a = i
    · subst hai
      rw [Function.update_self, Finset.mem_insert]
      tauto
    · rw [Function.update_of_ne hai]
      tauto

private theorem run_refreshLoop (Φ : Fn q N → Prop) (base b : ℕ)
    (X : (Fin N → ZMod q) → Fin n → ZMod q)
    (hN : ∀ i j : Fin n, i < j → b + pairIdx i j < N)
    (hΦ : ∀ i T, Φ fun z => acc (diag (X z)) (rnd b z) i T)
    (l : List (Fin n × Fin n)) (s : State q N) (ys : Fin n → WireId)
    (T : Fin n → Finset (Fin n)) (hnd : l.Nodup)
    (hl : ∀ p ∈ l, p.1 < p.2 ∧ p.2 ∉ T p.1 ∧ p.1 ∉ T p.2)
    (hidx : ∀ k (h : k < l.length), base + s.nextRand + k = b + pairIdx l[k].1 l[k].2)
    (hy : ∀ i, Has s (ys i) fun z => acc (diag (X z)) (rnd b z) i (T i)) :
    ∃ ys' t, ∃ T' : Fin n → Finset (Fin n), l.foldlM (refreshStepM base) ys s = (ys', t) ∧
      Step Φ s t (2 * l.length) l.length 0 ∧
      (∀ i, Has t (ys' i) fun z => acc (diag (X z)) (rnd b z) i (T' i)) ∧
      ∀ i j, j ∈ T i ∨ (i, j) ∈ l ∨ (j, i) ∈ l → j ∈ T' i := by
  induction l generalizing s ys T with
  | nil => exact ⟨ys, s, T, rfl, .refl s, hy, by simp⟩
  | cons p l ih =>
    obtain ⟨i, j⟩ := p
    obtain ⟨hpl, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hij, hj, hi⟩ : i < j ∧ j ∉ T i ∧ i ∉ T j := hl (i, j) (by simp)
    have hid : base + s.nextRand = b + pairIdx i j := hidx 0 (by simp)
    obtain ⟨u, eu, hu, hr⟩ := run_rand Φ s base (by rw [hid]; exact hN i j hij)
    have hr' : Has u (base + s.nextRand) fun z => rnd b z i j := by
      refine hr.congr fun z => ?_
      rw [hid]
      rfl
    have e₁ (z) : acc (diag (X z)) (rnd b z) i (T i) + rnd b z i j =
        acc (diag (X z)) (rnd b z) i (insert j (T i)) := by
      rw [acc_insert _ _ hj]
      simp [entry, hij, hij.ne]
    have e₂ (z) : acc (diag (X z)) (rnd b z) j (T j) - rnd b z i j =
        acc (diag (X z)) (rnd b z) j (insert i (T j)) := by
      rw [acc_insert _ _ hi]
      simp [entry, hij.ne, hij.ne', hij.not_gt, diag, sub_eq_add_neg]
    obtain ⟨c, v, ev, hv, hc⟩ := run_add Φ ((hy i).keep hu) hr' (by
      rw [funext e₁]
      exact hΦ i _)
    obtain ⟨d, w, ew, hw, hd⟩ := run_sub Φ (((hy j).keep hu).keep hv) (hr'.keep hv) (by
      rw [funext e₂]
      exact hΦ j _)
    have hs := (hu.trans hv).trans hw
    let T₁ := Function.update (Function.update T i (insert j (T i))) j (insert i (T j))
    let ys₁ := Function.update (Function.update ys i c) j d
    have mem := mem_step T hij.ne
    have hy₁ : ∀ a, Has w (ys₁ a) fun z => acc (diag (X z)) (rnd b z) a (T₁ a) := by
      intro a
      unfold ys₁ T₁
      by_cases haj : a = j
      · subst haj
        rw [Function.update_self, Function.update_self]
        exact hd.congr e₂
      · rw [Function.update_of_ne haj, Function.update_of_ne haj]
        by_cases hai : a = i
        · subst hai
          rw [Function.update_self, Function.update_self]
          exact (hc.congr e₁).keep hw
        · rw [Function.update_of_ne hai, Function.update_of_ne hai]
          exact (hy a).keep hs
    obtain ⟨ys', t, T', et, ht, hy', hT'⟩ := ih w ys₁ T₁ hnd' (by
        rintro ⟨a, a'⟩ ha
        obtain ⟨h₁, h₂, h₃⟩ := hl (a, a') (List.mem_cons_of_mem _ ha)
        have hne : ¬ (a = i ∧ a' = j) := fun h => hpl (by rw [← h.1, ← h.2]; exact ha)
        have hne' : ¬ (a = j ∧ a' = i) := fun h => by
          have h₁ : a < a' := h₁
          rw [h.1, h.2] at h₁
          exact absurd hij h₁.not_gt
        refine ⟨h₁, ?_, ?_⟩
        · change a' ∉ T₁ a
          rw [mem]
          tauto
        · change a ∉ T₁ a'
          rw [mem]
          tauto) (by
        intro k hk
        have h := hidx (k + 1) (by simpa using hk)
        have hn := hs.rand
        simp only [List.getElem_cons_succ] at h
        omega) hy₁
    refine ⟨ys', t, T', ?_, (hs.trans ht).cast ?_ ?_ rfl, hy', fun a a' h => hT' a a' ?_⟩
    · simp only [List.foldlM_cons, refreshStepM, BuildM.bind_apply, BuildM.pure_apply, eu, ev, ew]
      exact et
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      omega
    · rw [mem]
      simp only [List.mem_cons, Prod.mk.injEq] at h
      tauto

/-- The refresh gives the row sums of the masked matrix of the refresh. -/
theorem run_refresh (Φ : Fn q N → Prop) (base : ℕ) (s : State q N) (xs : Fin n → WireId)
    (X : (Fin N → ZMod q) → Fin n → ZMod q) (hx : ∀ i, Has s (xs i) fun z => X z i)
    (hN : base + s.nextRand + n * (n - 1) / 2 ≤ N)
    (hΦ : ∀ i T, Φ fun z => acc (diag (X z)) (rnd (base + s.nextRand) z) i T) :
    ∃ ys t, refreshM base xs s = (ys, t) ∧ Step Φ s t (n * (n - 1)) (n * (n - 1) / 2) 0 ∧
      ∀ i, Has t (ys i) fun z => acc (diag (X z)) (rnd (base + s.nextRand) z) i Finset.univ := by
  have hlen : (pairList n).length = n * (n - 1) / 2 := (length_pairList n).trans (card_pair n)
  have htwo : 2 * (pairList n).length = n * (n - 1) := by
    have h := two_mul_card_pair n
    rw [← length_pairList] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ (n + 1) n] at h
      rw [Nat.add_sub_cancel]
      omega
  obtain ⟨ys, t, T, et, ht, hy, hT⟩ := run_refreshLoop Φ base (base + s.nextRand) X
    (fun i j h => by have := pairIdx_lt h; omega) hΦ (pairList n) s xs (fun i => {i})
    (nodup_pairList n) (fun p hp => by
      have h := mem_pairList.mp hp
      exact ⟨h, by simp [h.ne'], by simp [h.ne]⟩)
    (fun k hk => by
      rw [pairIdx, Prod.mk.eta, (nodup_pairList n).idxOf_getElem])
    fun i => (hx i).congr fun z => by rw [acc_singleton]; simp [diag]
  refine ⟨ys, t, et, ht.cast htwo hlen rfl, fun i => ?_⟩
  have hu : T i = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro j
    refine hT i j ?_
    simp only [Finset.mem_singleton, mem_pairList]
    rcases lt_trichotomy i j with h | h | h
    · exact .inr (.inl h)
    · exact .inl h.symm
    · exact .inr (.inr h)
  rw [← hu]
  exact hy i

/-- The matrix of the refresh, as a function of the input sharing. -/
def refreshMatrix (x : Fin 1 → Fin n → ZMod q) : Fin n → Fin n → ZMod q := diag (x 0)

/-- The semantic gadget of the refresh. -/
abbrev refreshSem (n q : ℕ) :
    Gadget (Fin 1) (Fin 1) n n (ZMod q) (Pair n → ZMod q) (MaskedMatrix.Wire (Fin 1) n) :=
  MaskedMatrix.gadget refreshMatrix

theorem refreshSem_isSNI (n q : ℕ) [NeZero q] : IsSNI (refreshSem n q) (n - 1) := by
  refine gadget_isSNI (row := fun _ => true) ⟨fun x y i j h => ?_⟩
  have h : x 0 i = y 0 i := h 0
  simp [refreshMatrix, diag, h]

theorem refreshSem_implements (n q : ℕ) :
    Implements (refreshSem n q) (addEncoding n (ZMod q)) (addEncoding n (ZMod q))
      (fun s => s) := by
  intro x r k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine (sum_entry (refreshMatrix x) (ext r)).trans ?_
  simp [refreshMatrix, diag, addEncoding]

/-- The bijection of the random values, for one random value for each pair. -/
noncomputable def pairEquiv (n q : ℕ) :
    (Fin (n * (n - 1) / 2) → ZMod q) ≃ (Pair n → ZMod q) :=
  randEquiv _ (fun p => pairIdx p.1.1 p.1.2) (fun p => pairIdx_lt p.2)
    (fun _ _ h => pairIdx_inj h) (card_pair n)

/-- Each random value of the circuit is the random value of a pair. -/
theorem exists_pairEquiv (u : Fin (n * (n - 1) / 2)) : ∃ p, ∀ ρ, pairEquiv n q ρ p = ρ u := by
  obtain ⟨p, hp⟩ := exists_randEquiv (fun p : Pair n => pairIdx p.1.1 p.1.2)
    (fun p => pairIdx_lt p.2) (fun _ _ h => pairIdx_inj h) (card_pair n) u
  exact ⟨p, fun ρ => congrArg ρ (Fin.ext hp)⟩

/-- Sums of entries read the random values of the pairs `i < j` only. -/
theorem acc_congr {V : Type*} [AddCommGroup V] {m r r' : Fin n → Fin n → V}
    (h : ∀ i j, i < j → r i j = r' i j) (i : Fin n) (T : Finset (Fin n)) :
    acc m r i T = acc m r' i T := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [entry, hij, hij.ne, h i j hij]
  · simp [entry]
  · simp [entry, hij.ne', hij.not_gt, h j i hij]

theorem rnd_inputs {m : ℕ} (x : Fin m → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q)
    {i j : Fin n} (h : i < j) :
    rnd (randId m n 0) (inputs x ρ) i j = ext (pairEquiv n q ρ) i j := by
  rw [ext, dite_eq_left h]
  exact look_rand x ρ (pairIdx_lt h)

end ModQ

/-- The program of the refresh over `ZMod q`. -/
def modRefreshBody (n q : ℕ) :
    BuildM (modSignature q) (1 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let ys ← ModQ.refreshM (randId 1 n 0) fun i : Fin n => shareId n 0 i
  pure [List.ofFn ys]

/-- The refresh `RefreshADD` with `n` shares and `n * (n - 1) / 2` random values. -/
def modRefresh (n q : ℕ) : MaskedCircuit (modSignature q) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n * (n - 1) / 2) (modRefreshBody n q)

namespace ModQ

theorem run_modRefresh (Φ : Fn q (1 * n + n * (n - 1) / 2) → Prop)
    (hΦ : ∀ (i : Fin n) T, Φ fun z =>
      acc (diag fun i : Fin n => look z (shareId n 0 i)) (rnd (randId 1 n 0) z) i T) :
    ∃ ys t, (modRefreshBody n q).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t (n * (n - 1)) (n * (n - 1) / 2) 0 ∧
      ∀ i : Fin n, Has t (ys i) fun z =>
        acc (diag fun i : Fin n => look z (shareId n 0 i)) (rnd (randId 1 n 0) z) i
          Finset.univ := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_refresh Φ (randId 1 n 0) (BuildState.empty _ _)
    (fun i : Fin n => shareId n 0 i) (fun z i => look z (shareId n 0 i))
    (fun i => has_input _ (shareId_lt _ (0 : Fin 1) i)) le_rfl hΦ
  refine ⟨ys, t, ?_, ht, hy⟩
  simp only [BuildM.run', modRefreshBody, BuildM.bind_apply, BuildM.pure_apply, et]

private theorem refresh_acc (x : Fin 1 → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q)
    (i : Fin n) (T : Finset (Fin n)) :
    acc (diag fun i : Fin n => look (inputs x ρ) (shareId n 0 i))
      (rnd (randId 1 n 0) (inputs x ρ)) i T =
        acc (refreshMatrix x) (ext (pairEquiv n q ρ)) i T := by
  rw [acc_congr fun i j h => rnd_inputs x ρ h]
  exact congrArg (fun y => acc (diag y) (ext (pairEquiv n q ρ)) i T)
    (funext fun i => look_share x ρ 0 i)

theorem modRefresh_refines (n q : ℕ) :
    ((modRefresh n q).toGadget (modInterp q)).Refines (refreshSem n q) (pairEquiv n q) := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_modRefresh (Carried (refreshSem n q) (pairEquiv n q))
    fun i T => ⟨.acc i T, fun x ρ => refresh_acc x ρ i T⟩
  refine refines_of_run et _ _ ⟨.zero, fun _ _ => rfl⟩ (ht.cov (covered_inputs
    (fun i j => ⟨.share i j, fun _ _ => rfl⟩) fun u => ?_)) fun x ρ j => ?_
  · obtain ⟨p, hp⟩ := exists_pairEquiv (q := q) u
    exact ⟨.rand p, fun _ => hp⟩
  · rw [(hy j).val]
    exact refresh_acc x ρ j _

end ModQ

theorem modRefresh_buildOk (n q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (modRefreshBody n q) = true := by
  obtain ⟨ys, t, et, ht, hy⟩ :=
    ModQ.run_modRefresh (n := n) (q := q) (fun _ => True) fun _ _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- The cost is `n * (n - 1)` gates. -/
theorem modRefresh_size (n q : ℕ) : (modRefresh n q).size = n * (n - 1) := by
  obtain ⟨ys, t, et, ht, _⟩ :=
    ModQ.run_modRefresh (n := n) (q := q) (fun _ => True) fun _ _ => trivial
  change (modRefreshBody n q).run'.2.size = _
  rw [et, ht.size]
  exact Nat.zero_add _

theorem modRefresh_randCount (n q : ℕ) : (modRefresh n q).randCount = n * (n - 1) / 2 := rfl

/-- Correctness: the refresh keeps the secret. -/
theorem modRefresh_implements (n q : ℕ) :
    Implements ((modRefresh n q).toGadget (modInterp q)) (addEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s => s) :=
  (ModQ.modRefresh_refines n q).implements (ModQ.refreshSem_implements n q)

/-- The refresh `RefreshADD` is `(n - 1)`-SNI. -/
theorem modRefresh_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((modRefresh n q).toGadget (modInterp q)) (n - 1) :=
  (ModQ.modRefresh_refines n q).isSNI (ModQ.refreshSem_isSNI n q)

end Masking
