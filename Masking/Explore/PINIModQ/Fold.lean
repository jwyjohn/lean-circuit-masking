/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Conversion
public import Masking.Explore.PINIModQ.Reduction

/-!
# The modular fold

Each leaf supplies a fresh Boolean sharing of a single input word.
Each internal sum uses the compact prefix core followed by reduction.
With all probes inside the fold and a total budget below the share
count, only probes in a leaf require its original word. For `0 < q`,
`2 * q ≤ 2 ^ k` and input words below `q`, each step gives a canonical sum.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv.KS

variable {n k N base z q : ℕ}

/-- For probes `P` inside the addition and `P.card + O.card < n`, both operands
have separate index budgets of at most `P.card`. -/
theorem combine_transfer (q : ℕ) (s : Word.State k N) (xs ys : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + (prefixRand n k + reduceRand n k) ≤ N) :
    ∃ zs t d, combineM base z q xs ys s = (zs, t) ∧
      Step s t (prefixGates n k + reduceGates n k) (prefixRand n k + reduceRand n k) d ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, 0 < n → total t zs x = conditionalSub q (total s xs x + total s ys x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t (prefixRand n k + reduceRand n k)
            (pick xs X ∪ pick ys Y) (P ∪ pick zs O) := by
  obtain ⟨ss, u, eu, hu, ku, lu, vu, su⟩ := prefix_transfer s xs ys hx hy lx ly (by omega)
  obtain ⟨zs, t, et, ht, kt, lt, vt, st⟩ := reduce_transfer q u ss (hu.valid hz)
    (fun x => (hu.old _ _ hz).trans (vz x)) ku lu (by rw [hu.rand]; omega)
  refine ⟨zs, t, _, (bind_run eu).trans et, hu.trans ht, kt, lt,
    fun x hn => by rw [vt _ hn, vu], fun P O hP hc => ?_⟩
  obtain ⟨L, R, c, hl, hR, cover⟩ := split_region s u t P hP
  obtain ⟨A, ca, ta⟩ := st R O hR (by omega)
  obtain ⟨X, Y, cx, cy, tb⟩ := su L A hl (by omega)
  exact ⟨A ∪ X, A ∪ Y, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), PINIConv.KS.join tb ta cover Finset.Subset.rfl⟩

/-- Value invariant for a nonempty suffix of the input list. -/
def Represents (q : ℕ) (xs : List (BitVec k)) (y : BitVec k) : Prop :=
  0 < q → 2 * q ≤ 2 ^ k → (∀ a ∈ xs, a.toNat < q) →
    y.toNat = (xs.map BitVec.toNat).sum % q

private theorem represents_cons {a y : BitVec k} {xs : List (BitVec k)}
    (h : Represents q xs y) : Represents q (a :: xs) (conditionalSub q (a + y)) := by
  intro hq hk hxs
  have ha := hxs a List.mem_cons_self
  have hy := h hq hk fun b hb => hxs b (List.mem_cons_of_mem _ hb)
  rw [conditionalSub_add hq hk _ _ ha (hy.trans_lt (Nat.mod_lt _ hq)), hy, Nat.add_mod_mod,
    List.map_cons, List.sum_cons]

private theorem leaf (s : Word.State k N) (a : WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (ha : Known base s [a]) (hr : base + s.nextRand + n ≤ N) :
    ∃ ys t, reshareM base z (n + 1) a s = (ys, t) ∧ Step s t (2 * n) n 0 ∧
      Known base t ys ∧ ys.length = n + 1 ∧ (∀ x, total t ys x = valAt s x a) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ D : Finset WireId, D.card ≤ P.card ∧
          (∀ j ∈ D, j ∈ [a]) ∧ Transfer base s t n D (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, ky, ly, sim⟩ := sim_reshare s a hz vz ha hr
  obtain ⟨ys', t', et', _, _, _, vy, _⟩ := run_reshare s a hz vz (ha.valid a (by simp)) hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  refine ⟨ys, t, et, ht, ky, ly, vy, fun P O hP hc => ⟨_, ?_, ?_, sim P O hP hc⟩⟩
  · split
    · simp
    · rename_i hp
      exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hp)
  · split <;> simp

/-- For probes `P` inside the fold and `P.card + O.card < n + 1`, at most `P.card`
original inputs suffice. The value guarantee uses the bounds in `Represents`. -/
theorem fold_transfer (q : ℕ) (s : Word.State k N) (a : WireId) (rest : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s (a :: rest))
    (hr : base + s.nextRand + foldRand (n + 1) k rest.length ≤ N) :
    ∃ zs t d, foldM base z (n + 1) q a rest s = (zs, t) ∧
      Step s t (foldGates (n + 1) k rest.length) (foldRand (n + 1) k rest.length) d ∧
      Known base t zs ∧ zs.length = n + 1 ∧
      (∀ x, Represents q ((a :: rest).map (valAt s x)) (total t zs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ D : Finset WireId, D.card ≤ P.card ∧
          (∀ j ∈ D, j ∈ a :: rest) ∧
          Transfer base s t (foldRand (n + 1) k rest.length) D (P ∪ pick zs O) := by
  induction rest generalizing a s with
  | nil =>
    simp only [List.length_nil, foldRand, foldGates, Nat.add_sub_cancel, Nat.zero_mul,
      Nat.add_zero, foldM] at hr ⊢
    obtain ⟨ys, t, et, ht, ky, ly, vy, sim⟩ := leaf s a hz vz hx hr
    refine ⟨ys, t, 0, et, ht, ky, ly, fun x _ _ h => ?_, sim⟩
    have ha : (valAt s x a).toNat < q := h _ (by simp)
    simp [vy, Nat.mod_eq_of_lt ha]
  | cons b rest ih =>
    have budget : foldRand (n + 1) k (b :: rest).length =
        n + foldRand (n + 1) k rest.length +
          (prefixRand (n + 1) k + reduceRand (n + 1) k) := by
      simp only [foldRand, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul]
      omega
    rw [budget] at hr
    have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
    have hb : Known base s (b :: rest) := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    obtain ⟨xs, u, eu, hu, ku, lu, vu, su⟩ := leaf (n := n) s a hz vz ha (by omega)
    obtain ⟨ys, v, d, ev, hv, kv, lv, vv, sv⟩ := ih u b (hu.valid hz)
      (fun x => (hu.old _ _ hz).trans (vz x)) (hb.keep hu) (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨zs, t, e, et, ht, kt, lt, vt, st⟩ := combine_transfer q v xs ys (huv.valid hz)
      (fun x => (huv.old _ _ hz).trans (vz x)) (ku.keep hv) kv lu lv (by rw [huv.rand]; omega)
    refine ⟨zs, t, _, ?_, (huv.trans ht).cast ?_ budget.symm rfl, kt, lt,
      fun x => ?_, fun P O hP hc => ?_⟩
    · rw [foldM]
      exact (bind_run eu).trans ((bind_run ev).trans et)
    · simp only [foldGates, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul]
      omega
    · have value := vv x
      rw [hu.map hb.valid] at value
      rw [vt x (by omega), total_keep hv ku.valid, vu, List.map_cons]
      exact represents_cons value
    obtain ⟨L, Q, c₁, hl, hQ, m₁⟩ := split_region s u t P hP
    obtain ⟨M, R, c₂, hm, hR, m₂⟩ := split_region u v t Q hQ
    obtain ⟨X, Y, cx, cy, tr⟩ := st R O hR (by omega)
    obtain ⟨D, cd, hd, tm⟩ := sv M Y hm (by omega)
    obtain ⟨A, ca, hA, tl⟩ := su L X hl (by omega)
    have right := join_pick tm tr m₂ ku lu X (by rw [Finset.union_comm])
    have all := join_keep tl right m₁ D hb hd (by rw [Finset.union_comm])
    refine ⟨A ∪ D, (Finset.card_union_le _ _).trans (by omega), fun j hj => ?_,
      all.cast (by omega)⟩
    exact List.mem_cons.mpr ((Finset.mem_union.mp hj).imp
      (fun h => List.mem_singleton.mp (hA j h)) (hd j))

end Masking.PINIModQ
