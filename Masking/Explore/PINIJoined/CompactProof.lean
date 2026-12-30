/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactLoop
public import Masking.Explore.PINIJoined.CarryProof
public import Masking.Explore.PINIJoined.PrefixBounds

/-!
# Correctness, PINI and costs of prefix addition with linear refreshes

The core starts at the empty program and emits no constants. The
simulation covers all input ports and gates. An SNI refresh of the first
operand yields PINI. For at least two shares and two bits, the compact
circuit saves two constant gates once and `2*n^2-n` gates per full round.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS

private theorem compact_run (n k : ℕ) :
    let m := ksRounds k - 1
    let r := ksAddRand n (ksRounds k)
    let s := BuildState.empty (wordSignature k) (2 * n + r)
    ∃ zs t, (compactBody n k).run' = ([zs], t) ∧
      Step s t (6 * n ^ 2 + n + m * (7 * n ^ 2 - 2 * n)) r
        (2 * (n * n) + m * (2 * (n * n))) ∧
      Valid t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = total s (shareIds n 0) x + total s (shareIds n 1) x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)),
        (∀ j ∈ P, Region (randId 2 n 0) s t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer (randId 2 n 0) s t r
            (pick (shareIds n 0) (O ∪ X) ∪ pick (shareIds n 1) (O ∪ Y)) (P ∪ pick zs O) := by
  intro m r s
  let xs := shareIds n 0
  let ys := shareIds n 1
  have hx := known_shares s 0 (by decide)
  have hy := known_shares s 1 (by decide)
  have lx : xs.length = n := by simp [xs, shareIds]
  have ly : ys.length = n := by simp [ys, shareIds]
  have er : r = n * (n - 1) / 2 + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 := rfl
  have hr : randId 2 n 0 + s.nextRand = 2 * n := rfl
  obtain ⟨ps, p, ep, hp, kp, lp, vp, sp⟩ := part_xor s xs ys hx hy lx ly (by rw [hr]; omega)
  obtain ⟨gs, g, eg, hg, kg, lg, vg, sg⟩ :=
    part_isw p xs ys (hx.keep hp) (hy.keep hp) lx ly (by rw [hp.rand, Nat.add_zero, hr]; omega)
  have hpg := hp.trans hg
  obtain ⟨ds, u, eu, hu, kd, ld, vu, su⟩ :=
    compactLoop_transfer m 0 g ps gs (kp.keep hg) kg lp lg
      (by rw [hpg.rand, ← Nat.add_assoc, hr]; omega)
  have hpu := hpg.trans hu
  obtain ⟨cs, v, ev, hv, kc, lc, vv, sv⟩ :=
    part_unary (unary_shl 1) (isXorLinear_shiftLeft _) u ds kd ld
      (by rw [hpu.rand, ← Nat.add_assoc, hr]; omega)
  have hgv := (hg.trans hu).trans hv
  have hpv := hp.trans hgv
  obtain ⟨zs, t, et, ht, kz, lz, vt, st⟩ :=
    part_xor v ps cs (kp.keep hgv) kc lp lc (by rw [hpv.rand, ← Nat.add_assoc, hr]; omega)
  refine ⟨zs, t, ?_, (hpv.trans ht).cast ?_ (by omega) (by omega), kz.valid, lz,
    fun x => ?_, fun P O hP hc => ?_⟩
  · exact (bind_run ep).trans ((bind_run eg).trans ((bind_run eu).trans
      ((bind_run ev).trans (bind_run et))))
  · have := iswGates_add n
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
  have t₄₅ := join_pick t₄ t₅ m₄ (kp.keep (hg.trans hu)) lp (O ∪ D) (by rw [Finset.union_comm])
  have t₃₄₅ := join_pick t₃ t₄₅ m₃ (kp.keep hg) lp (O ∪ D) Finset.Subset.rfl
  have t₂₃₄₅ := join_pick t₂ t₃₄₅ m₂ kp lp (O ∪ D ∪ A) (by
    rw [pick_union ps (O ∪ D)]
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto)
  have keep (j) (hj : j ∈ pick xs X ∪ pick ys Y) : j ∈ xs ++ ys :=
    (Finset.mem_union.mp hj).elim (fun e => List.mem_append_left _ (pick_mem lx e))
      (fun e => List.mem_append_right _ (pick_mem ly e))
  have h := join_keep t₁ t₂₃₄₅ m₁ _ (hx.append hy) keep (by rw [Finset.union_comm])
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₂.card) :
      (D ∪ A ∪ L ∪ I).card ≤ P.card := by
    have := Finset.card_union_le D A
    have := Finset.card_union_le (D ∪ A) L
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨D ∪ A ∪ L ∪ X, D ∪ A ∪ L ∪ Y, extra X cX, extra Y cY,
    (h.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  simp only [← Finset.union_assoc]
  rw [pick_union (shareIds n 0) _ X, pick_union (shareIds n 1) _ Y]
  intro j hj
  simp only [xs, ys, Finset.mem_union] at hj ⊢
  tauto

/-- The core passes the gate, allocation counter and output checks. -/
theorem compactCore_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (ksAddRand n (ksRounds k)) (compactBody n k) = true := by
  obtain ⟨zs, t, et, ht, hz, lz, _⟩ := compact_run n k
  exact buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hz lz

/-- The compact core computes the sum of the two decoded operands. -/
theorem compactCore_implements (n k : ℕ) :
    Implements ((compactCore n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  obtain ⟨zs, t, et, _, _, lz, vt, _⟩ := compact_run n k
  intro x ρ i
  refine (congrArg (List.foldr (· ^^^ ·) 0) (output_list et lz x ρ i)).trans ((vt _).trans ?_)
  exact congrArg₂ (· + ·) (total_shares _ x ρ 0) (total_shares _ x ρ 1)

/-- The linear refreshes preserve the separate index budgets. -/
theorem compactCore_separateIndices (n k : ℕ) :
    SeparateIndices ((compactCore n k).toGadget (wordInterp k)) (n - 1) := by
  obtain ⟨zs, t, et, ht, _, lz, _, sim⟩ := compact_run n k
  exact separateIndices_of_transfer (compactBody n k) et lz ht sim

/-- The core uses one initial product, two products per full round and
one product in the final generate update. -/
theorem compactCore_cost (n k : ℕ) :
    (compactCore n k).size = 6 * n ^ 2 + n + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) ∧
    (compactCore n k).randCount = (3 * ksRounds k - 1) * (n * (n - 1) / 2) := by
  obtain ⟨zs, t, et, ht, _⟩ := compact_run n k
  refine ⟨?_, ksAddRand_eq _ _ (one_le_ksRounds k)⟩
  change (compactBody n k).run'.2.size = _
  rw [et]
  simpa [BuildState.empty] using ht.size

section Refresh

variable {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
  (h : c.WellFormed)

/-- The compact addition works with any complete SNI refresh at order
`n - 1`. The output selections and the full input layout are valid. -/
theorem compactAfter_spec (hc : c.Complete)
    (hi : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)) (hp : IsSNI (c.toGadget (wordInterp k)) (n - 1)) :
    (compactAfter c h).WellFormed ∧ (compactAfter c h).Complete ∧
    Implements ((compactAfter c h).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧ ∀ t, IsPINI ((compactAfter c h).toGadget (wordInterp k)) t :=
  ⟨seqCircuit_wellFormed _ _ _ (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
      (compactCore_buildOk n k)), seqCircuit_complete _ _ _ (onFirst_complete hc),
    seqCircuit_implements (wordInterp k) (compactCore_implements n k) (onFirst_implements _ hi),
    (onFirst_seq_isPINI c h (readsRands_build 2 n n 1 _ (compactBody n k)) hp
      (compactCore_separateIndices n k)).each_order⟩

/-- The refresh and the compact core use disjoint tapes and gates. -/
theorem compactAfter_cost :
    (compactAfter c h).size = c.size + (compactCore n k).size ∧
    (compactAfter c h).randCount = c.randCount + (compactCore n k).randCount :=
  ⟨rfl, rfl⟩

end Refresh

private theorem compact_spec (n k : ℕ) :
    (compactAdd n k).WellFormed ∧ (compactAdd n k).Complete ∧
    Implements ((compactAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧ ∀ t, IsPINI ((compactAdd n k).toGadget (wordInterp k)) t := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [compactAdd, ite_eq_left h]
    exact ⟨piniAdd_wellFormed n k, piniAdd_complete n k, piniAdd_implements n k, piniAdd_isPINI n k⟩
  rw [compactAdd, ite_eq_right h]
  exact compactAfter_spec _ _ (MaskedCircuit.complete_build 1 n n 1 _ (fullRefreshBody n k))
    (fullRefresh_implements n k) (fullRefresh_isSNI n k)

/-- Each output position selects a wire. -/
theorem compactAdd_wellFormed (n k : ℕ) : (compactAdd n k).WellFormed :=
  (compact_spec n k).1

/-- The circuit has a port for each input share and each declared random word. -/
theorem compactAdd_complete (n k : ℕ) : (compactAdd n k).Complete :=
  (compact_spec n k).2.1

/-- The compact circuit implements addition for every sharing and tape. -/
theorem compactAdd_implements (n k : ℕ) :
    Implements ((compactAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) :=
  (compact_spec n k).2.2.1

/-- The circuit with linear refreshes satisfies PINI at every order. -/
theorem compactAdd_isPINI (n k t : ℕ) :
    IsPINI ((compactAdd n k).toGadget (wordInterp k)) t :=
  (compact_spec n k).2.2.2 t

/-- With `n + 1` shares the circuit protects against `n` probes. -/
theorem compactAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((compactAdd (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (compactAdd_isPINI (n + 1) k n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

/-- Linear refreshes keep the random word count at every share count and width. -/
theorem compactAdd_randCount (n k : ℕ) :
    (compactAdd n k).randCount = (ksPiniAdd n k).randCount := by
  unfold compactAdd ksPiniAdd
  split <;> rfl

/-- Small parameters use only a share-wise operation. -/
theorem compactAdd_cost_small (n k : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (compactAdd n k).size = n ∧ (compactAdd n k).randCount = 0 := by
  rw [compactAdd, ite_eq_left h]
  exact piniAdd_cost_small n k h

/-- Exact cost with the linear refreshes and a full refresh of the first operand. -/
theorem compactAdd_cost (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (compactAdd n k).size = 7 * n ^ 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n) ∧
    (compactAdd n k).randCount = 3 * ksRounds k * (n * (n - 1) / 2) := by
  refine ⟨?_, (compactAdd_randCount n k).trans (ksPiniAdd_cost n k hn hk).2⟩
  rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega),
    (compactAfter_cost _ _).1, fullRefresh_size, (compactCore_cost n k).1,
    Nat.mul_sub, Nat.mul_one, ← pow_two]
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

/-- For `n,k ≥ 2`, the compact adder saves two constant gates once and
`2*n^2-n` gates for each of the `ksRounds k - 1` full rounds. -/
theorem compactAdd_savings (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (ksPiniAdd n k).size =
      (compactAdd n k).size + 2 + (ksRounds k - 1) * (2 * n ^ 2 - n) := by
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  rw [(ksPiniAdd_cost n k hn hk).1, (compactAdd_cost n k hn hk).1,
    show 9 * n ^ 2 - 3 * n = (7 * n ^ 2 - 2 * n) + (2 * n ^ 2 - n) by omega,
    Nat.mul_add]
  omega

/-- The gate saving is strict for every nontrivial parameter pair. -/
theorem compactAdd_size_lt_ksPiniAdd_iff (n k : ℕ) :
    (compactAdd n k).size < (ksPiniAdd n k).size ↔ 2 ≤ n ∧ 2 ≤ k := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [(compactAdd_cost_small n k h).1, (ksPiniAdd_cost_small n k h).1]
    omega
  rw [compactAdd_savings n k (by omega) (by omega)]
  omega

end Masking.PINIJoined
