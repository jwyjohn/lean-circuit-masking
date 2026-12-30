/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Prefix
public import Masking.Explore.PINIModQ.Selection

/-!
# Conditional subtraction inside a program

The second operand of the addition is public. For a query on
the selected difference indices, the adder simulation asks for the
same indices of the sum and extra indices for its own probes.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS

variable {k N base n z : ℕ}

private theorem constant_transfer {s u : Word.State k N} {v : BitVec k}
    (hu : Step s u 1 0 0) (vu : ∀ x, valAt u x (N + s.size) = v)
    (hr : base + s.nextRand ≤ N) (Q : Finset WireId) (hq : ∀ j ∈ Q, Region base s u j) :
    Transfer base s u 0 ∅ (Q ∪ ∅) := by
  have he (j) (hj : j ∈ Q) : j = N + s.size := by
    rcases region_cases hu (hq j hj) with h | ⟨i, _⟩
    · rw [hu.size] at h
      exact Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1
    · exact i.elim0
  rw [Finset.union_empty]
  have hn : Known base s [] := by simp [Known]
  exact Transfer.deterministic hu hr hn (by simp) (fun j hj => (he j hj).symm ▸ hu.last)
    (fun x y _ j hj => by rw [he j hj, vu, vu])

/-- For regional probes `P` and output requests `O` with `P.card + O.card < n`,
an embedded adder uses `O ∪ X` and `O ∪ Y`. Each extra set has size at most `P.card`. -/
def SumTransfer (n base g r d : ℕ)
    (adder : ℕ → List WireId → List WireId → BuildM (wordSignature k) N (List WireId)) : Prop :=
  ∀ (s : Word.State k N) (xs ys : List WireId),
    Known base s xs → Known base s ys → xs.length = n → ys.length = n →
    base + s.nextRand + r ≤ N →
    ∃ zs t, adder base xs ys s = (zs, t) ∧ Step s t g r d ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t r (pick xs (O ∪ X) ∪ pick ys (O ∪ Y)) (P ∪ pick zs O)

/-- The public operand needs no simulation inputs. The selection releases
the output index budget before the adder simulation runs. -/
theorem reduce_with_transfer {g r d : ℕ}
    {adder : ℕ → List WireId → List WireId → BuildM (wordSignature k) N (List WireId)}
    (ha : SumTransfer n base g r d adder) (q : ℕ) (s : Word.State k N) (ss : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hs : Known base s ss) (ls : ss.length = n)
    (hr : base + s.nextRand + (r + selectRand n) ≤ N) :
    ∃ zs t, reduceWithM adder base z q ss s = (zs, t) ∧
      Step s t (1 + g + (4 * n + n * (n - 1) + iswGates n)) (r + selectRand n)
        (d + (n + n * n)) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, 0 < n → total t zs x = conditionalSub q (total s ss x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (r + selectRand n) (pick ss A) (P ∪ pick zs O) := by
  obtain ⟨u, eu, hu, vu⟩ := run_const s (-(BitVec.ofNat k q))
  let cs := onesShares z (N + s.size) n
  have zero (x) : valAt u x z = 0 := (hu.old _ _ hz).trans (vz x)
  have lc : cs.length = n := by cases n <;> simp [cs, onesShares]
  have fixed (j) (hj : j ∈ cs) : j < N + u.size ∧ ∃ w, ∀ x, valAt u x j = w := by
    cases n with
    | zero => simp [cs, onesShares] at hj
    | succ n =>
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hu.last, _, vu⟩
      · rw [List.eq_of_mem_replicate hj]
        exact ⟨hu.valid hz, _, zero⟩
  have kc : Known base u cs := by
    intro j hj
    obtain ⟨h, _, hv⟩ := fixed j hj
    exact ⟨h, fun x y _ => (hv x).trans (hv y).symm⟩
  obtain ⟨ds, v, ev, hv, kd, ld, vv, sv⟩ :=
    ha u ss cs (hs.keep hu) kc ls lc (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨zs, t, et, ht, kt, lt, vt, st⟩ :=
    select_transfer v ss ds (hs.keep huv) kd ls ld (by rw [huv.rand]; omega)
  refine ⟨zs, t, ?_, (huv.trans ht).cast rfl (by omega) (by omega), kt, lt,
    fun x hn => ?_, fun P O hP hc => ?_⟩
  · unfold reduceWithM
    rw [ls]
    exact (bind_run eu).trans ((bind_run ev).trans et)
  · have vc : total u cs x = -(BitVec.ofNat k q) := by
      cases n with
      | zero => omega
      | succ n =>
        change valAt u x (N + s.size) ^^^ total u (List.replicate n z) x = _
        rw [vu, total_replicate x (zero x)]
        simp
    rw [vt, total_keep huv hs.valid, vv, total_keep hu hs.valid, vc]
    simp only [conditionalSub, sub_eq_add_neg]
  obtain ⟨L, Q, c₁, hL, hQ, m₁⟩ := split_region s u t P hP
  obtain ⟨M, R, c₂, hM, hR, m₂⟩ := split_region u v t Q hQ
  obtain ⟨A, cA, ta⟩ := st R O hR (by omega)
  obtain ⟨X, Y, cX, _, tb⟩ := sv M A hM (by omega)
  have tb' : Transfer base u v _ (pick ss (A ∪ X)) _ := tb.remove (by
    intro j hj
    exact (Finset.mem_union.mp hj).imp_right fun h => (fixed j (pick_mem lc h)).2)
  have tr := join_pick tb' ta m₂ (hs.keep hu) ls A (by rw [Finset.union_comm])
  have tl := constant_transfer hu vu (by omega) L hL
  have all := join_pick tl tr m₁ hs ls (A ∪ X) (by
    rw [Finset.empty_union, pick_union]
    exact Finset.union_subset Finset.Subset.rfl Finset.subset_union_left)
  rw [Finset.empty_union] at all
  exact ⟨A ∪ X, (Finset.card_union_le _ _).trans (by omega), all.cast (by omega)⟩

/-- Simulate the prefix reduction in a larger circuit. The wire `z` holds zero.
With at least one share the output computes conditional subtraction on every word. -/
theorem reduce_transfer (q : ℕ) (s : Word.State k N) (ss : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hs : Known base s ss) (ls : ss.length = n)
    (hr : base + s.nextRand + reduceRand n k ≤ N) :
    ∃ zs t, reduceM base z q ss s = (zs, t) ∧
      Step s t (reduceGates n k) (reduceRand n k) (prefixAnds n k + (n + n * n)) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, 0 < n → total t zs x = conditionalSub q (total s ss x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (reduceRand n k) (pick ss A) (P ∪ pick zs O) :=
  reduce_with_transfer (adder := prefixM) (g := prefixGates n k) (r := prefixRand n k)
    (d := prefixAnds n k) prefix_transfer q s ss hz vz hs ls hr

/-- At positive share count the sum includes the public word.
For regional probes `P` and `P.card + O.card < n`, each probe costs
at most one index in addition to the requested output indices. -/
theorem prefix_const_transfer (b : BitVec k) (s : Word.State k N) (xs : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hs : Known base s xs) (ls : xs.length = n)
    (hr : base + s.nextRand + prefixRand n k ≤ N) :
    ∃ ys t, (do
      let c ← Word.const b
      prefixM base xs (onesShares z c xs.length) : BuildM (wordSignature k) N _) s = (ys,t) ∧
      Step s t (1 + prefixGates n k) (prefixRand n k) (prefixAnds n k) ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x, 0 < n → total t ys x = total s xs x + b) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (prefixRand n k) (pick xs (O ∪ A)) (P ∪ pick ys O) := by
  obtain ⟨u, eu, hu, vu⟩ := run_const s b
  let cs := onesShares z (N+s.size) n
  have zero (x) : valAt u x z = 0 := (hu.old _ _ hz).trans (vz x)
  have lc : cs.length = n := by cases n <;> simp [cs, onesShares]
  have fixed (j) (hj : j ∈ cs) : j < N + u.size ∧ ∃ w, ∀ x, valAt u x j = w := by
    cases n with
    | zero => simp [cs, onesShares] at hj
    | succ n =>
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hu.last, _, vu⟩
      · rw [List.eq_of_mem_replicate hj]
        exact ⟨hu.valid hz, _, zero⟩
  have kc : Known base u cs := by
    intro j hj
    obtain ⟨h, _, hv⟩ := fixed j hj
    exact ⟨h, fun x y _ => (hv x).trans (hv y).symm⟩
  obtain ⟨ys,t,et,ht,kt,lt,vt,st⟩ :=
    prefix_transfer u xs cs (hs.keep hu) kc ls lc (by rw [hu.rand]; exact hr)
  refine ⟨ys,t,?_,(hu.trans ht).cast rfl (by omega) (by omega),kt,lt,
    fun x hn => ?_,fun P O hP hc => ?_⟩
  · rw [ls]
    exact (bind_run eu).trans et
  · rw [vt, total_keep hu hs.valid]
    congr 1
    cases n with
    | zero => omega
    | succ n =>
      change valAt u x (N + s.size) ^^^ total u (List.replicate n z) x = _
      rw [vu, total_replicate x (zero x)]
      simp
  obtain ⟨L,R,c,hL,hR,m⟩ := split_region s u t P hP
  obtain ⟨X,Y,cX,_,tr⟩ := st R O hR (by omega)
  have tr' : Transfer base u t _ (pick xs (O ∪ X)) _ := tr.remove (by
    intro j hj
    exact (Finset.mem_union.mp hj).imp_right fun h => (fixed j (pick_mem lc h)).2)
  have all := join_pick (constant_transfer hu vu (by omega) L hL) tr' m hs ls (O ∪ X)
    (by rw [Finset.empty_union])
  rw [Finset.empty_union] at all
  exact ⟨X, by omega, all.cast (by omega)⟩

end Masking.PINIModQ
