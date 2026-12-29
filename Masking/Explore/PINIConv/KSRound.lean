/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSProgram

/-!
# Simulation of the two prefix updates

For probes `P` in the update region and output requests `O`, assume
`P.card + O.card < n`. The generate update requests at most `P.card + O.card`
old generate shares. Each update requests at most `P.card` propagate shares.
The refresh separates the two uses of the same input in the propagate update.
-/

@[expose] public section

namespace Masking.PINIConv.KS

open Cslib.Circuits Word BCZ Coron CGV

variable {k N base n : ℕ} {z o : WireId}

section Join

variable {s u t : Word.State k N} {r l : ℕ} {A B C D P Q R : Finset WireId}

/-- Join two transfers. The second part can also request selected known wires
that precede the first part. -/
theorem join_keep (h₁ : Transfer base s u r A (Q ∪ B))
    (h₂ : Transfer base u t l C (R ∪ D)) (cover : ∀ j ∈ P, j ∈ Q ∨ j ∈ R)
    (K : Finset WireId) {xs : List WireId} (hx : Known base s xs)
    (hK : ∀ j ∈ K, j ∈ xs) (hC : C ⊆ B ∪ K) :
    Transfer base s t (r + l) (A ∪ K) (P ∪ D) := by
  have h := (h₁.frame K hx hK).seq h₂ (by
    intro j hj
    exact (Finset.mem_union.mp (hC hj)).elim
      (fun e => Finset.mem_union_left _ (Finset.mem_union_right _ e)) (Finset.mem_union_right _))
  refine h.mono Finset.Subset.rfl ?_
  intro j hj
  rcases Finset.mem_union.mp hj with hp | hd
  · rcases cover j hp with hq | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hd)

/-- Join two transfers when the second part needs only the selected outputs of the first. -/
theorem join (h₁ : Transfer base s u r A (Q ∪ B))
    (h₂ : Transfer base u t l C (R ∪ D)) (cover : ∀ j ∈ P, j ∈ Q ∨ j ∈ R) (hC : C ⊆ B) :
    Transfer base s t (r + l) A (P ∪ D) := by
  refine (h₁.seq h₂ (hC.trans Finset.subset_union_right)).mono Finset.Subset.rfl ?_
  intro j hj
  rcases Finset.mem_union.mp hj with hp | hd
  · rcases cover j hp with hq | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hd)

/-- Keep a set of shares across a transfer. -/
theorem join_pick (h₁ : Transfer base s u r A (Q ∪ B))
    (h₂ : Transfer base u t l C (R ∪ D)) (cover : ∀ j ∈ P, j ∈ Q ∨ j ∈ R)
    {xs : List WireId} (hx : Known base s xs) (lx : xs.length = n) (S : Finset (Fin n))
    (hC : C ⊆ B ∪ pick xs S) :
    Transfer base s t (r + l) (A ∪ pick xs S) (P ∪ D) :=
  join_keep h₁ h₂ cover _ hx (fun _ hj => pick_mem lx hj) hC

end Join

/-- For probes in the region with `P.card + O.card < n`, request at most
`P.card` propagate shares and `P.card + O.card` generate shares. -/
theorem sim_gen (d : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hp : Known base s ps) (hg : Known base s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, ksGenM base d ps gs s = (ys, t) ∧
      Step s t (iswGates n + 2 * n) (n * (n - 1) / 2) (n * n) ∧ Known base t ys ∧
      ys.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (n * (n - 1) / 2) (pick ps X ∪ pick gs Y) (P ∪ pick ys O) := by
  obtain ⟨qs, u, eu, hu, hq, lq, su⟩ := sim_unary (unary_shl d) s gs hg lg (by omega)
  obtain ⟨rs, v, ev, hv, hs, ls, sv⟩ :=
    sim_isw u ps qs (hp.keep hu) hq lp lq (by rw [hu.rand]; exact hr)
  have huv := hu.trans hv
  obtain ⟨ys, t, et, ht, hy, ly, st⟩ :=
    sim_xorShares v gs rs (hg.keep huv) hs lg ls (by rw [huv.rand]; omega)
  refine ⟨ys, t, ?_, (huv.trans ht).cast (by omega) (by omega) (by omega),
    hy, ly, fun P O hP hc => ?_⟩
  · unfold ksGenM shlSharesByM
    exact (bind_run eu).trans ((bind_run ev).trans et)
  obtain ⟨P₁, R, c₁, h₁, hR, m₁⟩ := split_region s u t P hP
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R hR
  obtain ⟨L, cL, t₃⟩ := st P₃ O h₃
  have cOL := Finset.card_union_le O L
  obtain ⟨X, Y, cX, cY, t₂⟩ := sv P₂ (O ∪ L) h₂ (by omega)
  obtain ⟨H, cH, t₁⟩ := su P₁ Y h₁
  have t₂₃ := join_pick t₂ t₃ m₂ (hg.keep hu) lg (O ∪ L) (by rw [Finset.union_comm])
  have hK := hp.append hg
  have h := join_keep t₁ t₂₃ m₁ (pick ps X ∪ pick gs (O ∪ L)) hK
    (fun j hj => (Finset.mem_union.mp hj).elim
      (fun e => List.mem_append_left _ (pick_mem lp e))
      (fun e => List.mem_append_right _ (pick_mem lg e))) (by
        intro j hj
        simp only [Finset.mem_union] at hj ⊢
        grind)
  refine ⟨X, Y ∪ H ∪ (O ∪ L), by omega, ?_, (h.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  · have := Finset.card_union_le Y H
    have := Finset.card_union_le (Y ∪ H) (O ∪ L)
    omega
  · rw [pick_union gs (Y ∪ H)]
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind

private theorem constants (s : Word.State k N) (n : ℕ) (hz : z < N + s.size)
    (ho : o < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (vo : ∀ x, valAt s x o = BitVec.allOnes k) :
    ∀ j ∈ onesShares z o n, j < N + s.size ∧ ∃ a, ∀ x, valAt s x j = a := by
  cases n with
  | zero => simp [onesShares]
  | succ n =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨ho, _, vo⟩
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hz, _, vz⟩

/-- For probes in the region with `P.card + O.card < n`, request at most
`P.card` shares of the propagate input. -/
theorem sim_prop (d : ℕ) (s : Word.State k N) (ps : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Known base s ps) (lp : ps.length = n)
    (hr : base + s.nextRand + 2 * (n * (n - 1) / 2) ≤ N) :
    ∃ ys t, ksPropM base z o d ps s = (ys, t) ∧
      Step s t (n + 2 * iswGates n) (2 * (n * (n - 1) / 2)) (2 * (n * n)) ∧
      Known base t ys ∧ ys.length = n ∧ ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region base s t j) → P.card + O.card < n →
        ∃ X : Finset (Fin n), X.card ≤ P.card ∧
          Transfer base s t (2 * (n * (n - 1) / 2)) (pick ps X) (P ∪ pick ys O) := by
  obtain ⟨qs, u, eu, hu, hq, lq, su⟩ := sim_unary (unary_shl d) s ps hp lp (by omega)
  have hw := constants u n (hu.valid hz) (hu.valid ho)
    (fun x => (hu.old _ _ hz).trans (vz x)) (fun x => (hu.old _ _ ho).trans (vo x))
  have kw : Known base u (onesShares z o n) := by
    intro j hj
    obtain ⟨hj', a, ha⟩ := hw j hj
    exact ⟨hj', fun x y _ => (ha x).trans (ha y).symm⟩
  have lw : (onesShares z o n).length = n := by cases n <;> simp [onesShares]
  obtain ⟨rs, v, ev, hv, hs, ls, sv⟩ :=
    sim_isw u qs _ hq kw lq lw (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨ys, t, et, ht, hy, ly, st⟩ :=
    sim_isw v ps rs (hp.keep huv) hs lp ls (by rw [huv.rand]; omega)
  refine ⟨ys, t, ?_, (huv.trans ht).cast (by omega) (by omega) (by omega),
    hy, ly, fun P O hP hc => ?_⟩
  · unfold ksPropM shlSharesByM
    rw [lp]
    exact (bind_run eu).trans ((bind_run ev).trans et)
  obtain ⟨P₁, R, c₁, h₁, hR, m₁⟩ := split_region s u t P hP
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R hR
  obtain ⟨X, Y, cX, cY, t₃⟩ := st P₃ O h₃ (by omega)
  obtain ⟨U, V, cU, _, t₂⟩ := sv P₂ Y h₂ (by omega)
  obtain ⟨L, cL, t₁⟩ := su P₁ U h₁
  have t₂' : Transfer base u v _ (pick qs U) _ := t₂.remove (by
    intro j hj
    exact (Finset.mem_union.mp hj).imp_right fun e => (hw j (pick_mem lw e)).2)
  have t₂₃ := join_pick t₂' t₃ m₂ (hp.keep hu) lp X (by rw [Finset.union_comm])
  have h := join_pick t₁ t₂₃ m₁ hp lp X Finset.Subset.rfl
  refine ⟨U ∪ L ∪ X, ?_, ?_⟩
  · have := Finset.card_union_le U L
    have := Finset.card_union_le (U ∪ L) X
    omega
  · rw [pick_union ps (U ∪ L)]
    exact h.cast (by omega)

end Masking.PINIConv.KS
