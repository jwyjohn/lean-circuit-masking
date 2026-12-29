/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.SparseXor

/-!
# Prefix addition on the two child results

The right operand has zero padding. The shortened initial propagate
step still supplies the original propagate sharing to the final XOR.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV PINIConv.KS PINIJoined PINIModQ

namespace Direct

/-- The sparse core satisfies the two input budgets under the strict probe bound. -/
theorem sparse_sound (k : ℕ) : (sparse k).Sound := by
  intro n a N base z s xs ys ha hz vz hx hy lx ly hr
  let ws := List.replicate a z ++ ys
  have kw : Known base s ws := Known.append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hz, vz⟩)) hy
  have lw : ws.length = n := by simp [ws, ly]
  let m := ksRounds k - 1
  have er : prefixRand n k =
      n * (n - 1) / 2 + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 := rfl
  obtain ⟨ps, p, ep, hp, kp, lp, vp, sp⟩ := run_propagate s ha hx kw lx ly (by omega)
  obtain ⟨gs, g, eg, hg, kg, lg, vg, sg⟩ :=
    part_isw p xs ws (hx.keep hp) (kw.keep hp) lx lw (by rw [hp.rand]; omega)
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
  refine ⟨zs, t, _, (bind_run ep).trans ((bind_run eg).trans ((bind_run eu).trans
    ((bind_run ev).trans et))), (hpv.trans ht).cast ?_ (by omega) rfl, kz, lz,
    fun x => ?_, fun P O hP hc => ?_⟩
  · have := iswGates_add n
    simp only [prefixGates, sparse, id_eq, m]
    omega
  · have ea : total g ps x = ksP (total s xs x) (total s ys x) 0 := by
      rw [total_keep hg kp.valid, vp, ksP]
    have eb : total g gs x = ksG (total s xs x) (total s ys x) 0 := by
      rw [vg, total_keep hp hx.valid, total_keep hp kw.valid, total_append,
        total_replicate x (vz x), ksG]
      simp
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
  have keep (j) (hj : j ∈ pick xs X ∪ pick ws Y) : j ∈ xs ++ ws :=
    (Finset.mem_union.mp hj).elim (fun e => List.mem_append_left _ (pick_mem lx e))
      (fun e => List.mem_append_right _ (pick_mem lw e))
  have tr := join_keep t₁ gen m₁ _ (hx.append kw) keep (by rw [Finset.union_comm])
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₂.card) :
      (D ∪ A ∪ L ∪ I).card ≤ P.card := by
    have := Finset.card_union_le D A
    have := Finset.card_union_le (D ∪ A) L
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨_, _, extra X cX, extra Y cY, (tr.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  simp only [← Finset.union_assoc]
  rw [pick_union xs _ X, pick_union _ _ Y]
  intro j hj
  simp only [ws, Finset.mem_union] at hj ⊢
  tauto

private theorem saving (n k : ℕ) :
    Rec.treeSum (sparse k).gates n + leftCount n = piniRecA2BGates n k := by
  rw [← tree_left, piniRecA2BGates]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split _ hn, Rec.treeSum_split (fun i => i / 2) hn,
        Rec.treeSum_split (dense k).gates hn, ← ih (n / 2) (by omega), ← ih (n - n / 2) (by omega)]
      have : n ≤ prefixGates n k := by unfold prefixGates; omega
      simp only [Core.gates, sparse, dense, id_eq, Nat.sub_zero]
      omega
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

end Direct

open Direct

/-- The shortened tree has valid outputs and complete inputs. -/
theorem sparseRecA2B_interfaces (n k : ℕ) :
    (sparseRecA2B n k).WellFormed ∧ (sparseRecA2B n k).Complete :=
  ⟨(Core.spec (sparse_sound k) n).2.2.wf, MaskedCircuit.complete_build _ _ _ _ _ _⟩

/-- The sparse tree returns a Boolean sharing of the arithmetic sum. -/
theorem sparseRecA2B_implements (n k : ℕ) :
    Implements ((sparseRecA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) := (Core.spec (sparse_sound k) n).2.2.correct

/-- The sparse tree has PINI at every order. -/
theorem sparseRecA2B_isPINI (n k t : ℕ) :
    IsPINI ((sparseRecA2B n k).toGadget (wordInterp k)) t :=
  (Core.spec (sparse_sound k) n).2.2.secure.each_order t

/-- Probing security of the sparse tree with one more share than probes. -/
theorem sparseRecA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((sparseRecA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (sparseRecA2B_isPINI _ _ n).isNI.isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The total gate saving is the sum of the binary digit sums of the input indices. -/
theorem sparseRecA2B_savings (n k : ℕ) :
    (sparseRecA2B n k).size + leftCount n = (piniRecA2B n k).size ∧
    (sparseRecA2B n k).randCount = (piniRecA2B n k).randCount := by
  rw [sparseRecA2B, (Core.spec (sparse_sound k) n).2.1, piniRecA2B_size]
  exact ⟨Direct.saving n k, rfl⟩

/-- Every internal node saves at least one gate. -/
theorem sparseRecA2B_lt_iff (n k : ℕ) :
    (sparseRecA2B n k).size < (piniRecA2B n k).size ↔ 2 ≤ n := by
  rw [← (sparseRecA2B_savings n k).1, ← tree_left]
  by_cases hn : 2 ≤ n
  · rw [Rec.treeSum_split _ hn]
    omega
  rw [Rec.treeSum_leaf _ (by omega)]
  omega

end Masking.PINIConv
