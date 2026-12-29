/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Program

/-!
# Embedded prefix addition

The call can follow any earlier gates and random allocations. Its two
input lists may overlap. For probes inside the call and a total
budget below the share count, each operand supplies the requested
output indices and at most one extra index per probe.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS PINIJoined

variable {n k N base : ℕ}

/-- Count the gates outside the XOR-affine basis in the prefix addition.
They are the AND gates in the ISW products. -/
def prefixAnds (n k : ℕ) : ℕ :=
  2 * (n * n) + (ksRounds k - 1) * (2 * (n * n))

/-- Compute the sum. Simulate regional probes `P` and output indices `O` with
separate operand budgets when `P.card + O.card < n`. -/
theorem prefix_transfer (s : Word.State k N) (xs ys : List WireId)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + prefixRand n k ≤ N) :
    ∃ zs t, prefixM base xs ys s = (zs, t) ∧
      Step s t (prefixGates n k) (prefixRand n k) (prefixAnds n k) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t (prefixRand n k)
            (pick xs (O ∪ X) ∪ pick ys (O ∪ Y)) (P ∪ pick zs O) := by
  let m := ksRounds k - 1
  have er : prefixRand n k =
      n * (n - 1) / 2 + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 := rfl
  obtain ⟨ps, p, ep, hp, kp, lp, vp, sp⟩ := part_xor s xs ys hx hy lx ly (by omega)
  obtain ⟨gs, g, eg, hg, kg, lg, vg, sg⟩ :=
    part_isw p xs ys (hx.keep hp) (hy.keep hp) lx ly (by rw [hp.rand]; omega)
  have hpg := hp.trans hg
  obtain ⟨ds, u, eu, hu, kd, ld, vu, su⟩ :=
    compactLoop_transfer m 0 g ps gs (kp.keep hg) kg lp lg (by rw [hpg.rand]; omega)
  have hpu := hpg.trans hu
  obtain ⟨cs, v, ev, hv, kc, lc, vv, sv⟩ :=
    part_unary (unary_shl 1) (isXorLinear_shiftLeft _) u ds kd ld (by rw [hpu.rand]; omega)
  have hgv := (hg.trans hu).trans hv
  have hpv := hp.trans hgv
  obtain ⟨zs, t, et, ht, kz, lz, vt, st⟩ :=
    part_xor v ps cs (kp.keep hgv) kc lp lc (by rw [hpv.rand]; omega)
  refine ⟨zs, t, (bind_run ep).trans ((bind_run eg).trans ((bind_run eu).trans
    ((bind_run ev).trans et))), (hpv.trans ht).cast ?_ (by omega) ?_, kz, lz,
    fun x => ?_, fun P O hP hc => ?_⟩
  · have := iswGates_add n
    unfold prefixGates m
    omega
  · unfold prefixAnds m
    omega
  · have ea : total g ps x = ksP (total s xs x) (total s ys x) 0 := by
      rw [total_keep hg kp.valid, vp, ksP]
    have eb : total g gs x = ksG (total s xs x) (total s ys x) 0 := by
      rw [vg, total_keep hp hx.valid, total_keep hp hy.valid, ksG]
    have gen := vu x _ _ ea eb
    rw [Nat.zero_add, show m + 1 = ksRounds k from Nat.sub_add_cancel (one_le_ksRounds k)] at gen
    rw [vt, total_keep hgv kp.valid, vp, vv, gen]
    exact (add_eq_xor_ksG _ _ _ (le_two_pow_ksRounds k)).symm
  obtain ⟨P₁, Q₁, c₁, h₁, q₁, m₁⟩ := split_region s p t P hP
  obtain ⟨P₂, Q₂, c₂, h₂, q₂, m₂⟩ := split_region p g t Q₁ q₁
  obtain ⟨P₃, Q₃, c₃, h₃, q₃, m₃⟩ := split_region g u t Q₂ q₂
  obtain ⟨P₄, P₅, c₄, h₄, h₅, m₄⟩ := split_region u v t Q₃ q₃
  obtain ⟨D, cD, t₅⟩ := st P₅ O h₅
  obtain ⟨E, cE, t₄⟩ := sv P₄ (O ∪ D) h₄
  have := Finset.card_union_le O D
  have := Finset.card_union_le (O ∪ D) E
  obtain ⟨A, B, cA, cB, t₃⟩ := su P₃ (O ∪ D ∪ E) h₃ (by omega)
  obtain ⟨X, Y, cX, cY, t₂⟩ := sg P₂ B h₂ (by omega)
  obtain ⟨L, cL, t₁⟩ := sp P₁ (O ∪ D ∪ A) h₁
  have last := join_pick t₄ t₅ m₄ (kp.keep (hg.trans hu)) lp (O ∪ D) (by rw [Finset.union_comm])
  have loop := join_pick t₃ last m₃ (kp.keep hg) lp (O ∪ D) Finset.Subset.rfl
  have gen := join_pick t₂ loop m₂ kp lp (O ∪ D ∪ A) (by
    rw [pick_union ps (O ∪ D)]
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto)
  have keep (j) (hj : j ∈ pick xs X ∪ pick ys Y) : j ∈ xs ++ ys :=
    (Finset.mem_union.mp hj).elim (fun e => List.mem_append_left _ (pick_mem lx e))
      (fun e => List.mem_append_right _ (pick_mem ly e))
  have tr := join_keep t₁ gen m₁ _ (hx.append hy) keep (by rw [Finset.union_comm])
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₂.card) :
      (D ∪ A ∪ L ∪ I).card ≤ P.card := by
    have := Finset.card_union_le D A
    have := Finset.card_union_le (D ∪ A) L
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨_, _, extra X cX, extra Y cY, (tr.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  simp only [← Finset.union_assoc]
  rw [pick_union xs _ X, pick_union ys _ Y]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

end Masking.PINIModQ
