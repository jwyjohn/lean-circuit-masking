/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.CarryProgram
public import Masking.Explore.PINIModQ.Addition

/-!
# The carry loop in the conditional subtraction

The initial shifted carry and the unshifted product come from one
multiplication. The simulator combines the requests for their shares
before applying the multiplication theorem.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS PINIJoined

/-- For regional probes `P` and `P.card + O.card < n`, the carry adder
keeps separate index budgets for its two operands. -/
theorem carry_transfer {k N n base : ℕ} :
    SumTransfer n base (secAddGates n (k - 1) + n) (carryRand n k)
      (secAddAnds n (k - 1)) (carryM (k := k) (N := N)) := by
  intro s xs ys hx hy lx ly hr
  have er : carryRand n k = n * (n - 1) / 2 + (k - 2) * (n * (n - 1) / 2) := by
    simp only [carryRand, secAddRand, Nat.sub_sub]
  obtain ⟨ws, p, ep, hp, kw, lw, vp, sp⟩ := part_isw s xs ys hx hy lx ly (by omega)
  obtain ⟨as, a, ea, ha, ka, la, va, sa⟩ :=
    part_xor p xs ys (hx.keep hp) (hy.keep hp) lx ly (by rw [hp.rand]; omega)
  have hpa := hp.trans ha
  obtain ⟨first, u, eu, hu, kf, lf, vu, su⟩ := part_unary (unary_shl 1)
    (isXorLinear_shiftLeft _) a ws (kw.keep ha) lw (by rw [hpa.rand]; omega)
  have hpu := hpa.trans hu
  have room : base + u.nextRand + (k - 2) * (n * (n - 1) / 2) ≤ N := by
    rw [hpu.rand]
    omega
  have kau := ka.keep hu
  have kwu := kw.keep (ha.trans hu)
  obtain ⟨us, v, ev, hv, ku, lu, sv⟩ :=
    sim_carry (k - 2) u first as ws kf kau kwu lf la lw room
  obtain ⟨_, _, ev', _, _, _, vv⟩ :=
    run_carry (k - 2) u first as ws kf.valid kau.valid kwu.valid lf la lw room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ev.symm.trans ev')
  have hpv := hpu.trans hv
  obtain ⟨ds, t, et, ht, kd, ld, vt, st⟩ :=
    part_xor v as us (kau.keep hv) ku la lu (by rw [hpv.rand]; omega)
  refine ⟨ds, t, (bind_run ep).trans ((bind_run ea).trans ((bind_run eu).trans
    ((bind_run ev).trans et))), (hpv.trans ht).cast ?_ (by omega) ?_, kd, ld,
    fun x => ?_, fun P O hP hc => ?_⟩
  · rw [secAddGates, show k - 1 - 1 = k - 2 by omega]
    omega
  · rw [secAddAnds, show k - 1 - 1 = k - 2 by omega]
    omega
  · have ax : total u as x = total s xs x ^^^ total s ys x := by
      rw [total_keep hu ka.valid, va, total_keep hp hx.valid, total_keep hp hy.valid]
    have wx : total u ws x = total s xs x &&& total s ys x := by
      rw [total_keep (ha.trans hu) kw.valid, vp]
    have fx : total u first x = goubinU (total s xs x) (total s ys x) 1 := by
      rw [vu, total_keep ha kw.valid, vp]
      simp [goubinU]
    rw [vt, total_keep hv kau.valid, ax, vv x _ _ 1 ax wx fx]
    exact (add_eq_xor_goubinU _ _ (1 + (k - 2)) (by omega)).symm
  obtain ⟨P₁, Q₁, c₁, h₁, q₁, m₁⟩ := split_region s p t P hP
  obtain ⟨P₂, Q₂, c₂, h₂, q₂, m₂⟩ := split_region p a t Q₁ q₁
  obtain ⟨P₃, Q₃, c₃, h₃, q₃, m₃⟩ := split_region a u t Q₂ q₂
  obtain ⟨P₄, P₅, c₄, h₄, h₅, m₄⟩ := split_region u v t Q₃ q₃
  obtain ⟨B, cB, t₅⟩ := st P₅ O h₅
  have := Finset.card_union_le O B
  obtain ⟨U, A, W, cA, cU, t₄⟩ := sv P₄ (O ∪ B) h₄ (by omega)
  obtain ⟨L, cL, t₃⟩ := su P₃ U h₃
  obtain ⟨C, cC, t₂⟩ := sa P₂ (O ∪ B ∪ A) h₂
  have := Finset.card_union_le (U ∪ W) L
  obtain ⟨X, Y, cX, cY, t₁⟩ := sp P₁ (U ∪ W ∪ L) h₁ (by omega)
  have loop := join_pick t₄ t₅ m₄ kau la (O ∪ B) (by rw [Finset.union_comm])
  have shifted := join_keep t₃ loop m₃ (pick as (O ∪ B ∪ A) ∪ pick ws W)
    (ka.append (kw.keep ha)) (fun _ hj => (Finset.mem_union.mp hj).elim
      (fun h => List.mem_append_left _ (pick_mem la h))
      (fun h => List.mem_append_right _ (pick_mem lw h))) (by
        rw [pick_union as (O ∪ B) A]
        intro j hj
        simp only [Finset.mem_union] at hj ⊢
        tauto)
  have propagate := join_pick t₂ shifted m₂ kw lw (U ∪ W ∪ L) (by
    intro j hj
    simp only [pick_union, Finset.mem_union] at hj ⊢
    tauto)
  let I := O ∪ B ∪ A ∪ C
  have tr := join_keep t₁ propagate m₁ (pick xs I ∪ pick ys I) (hx.append hy)
    (fun _ hj => (Finset.mem_union.mp hj).elim (fun h => List.mem_append_left _ (pick_mem lx h))
      (fun h => List.mem_append_right _ (pick_mem ly h))) (by rw [Finset.union_comm])
  have extra (S : Finset (Fin n)) (h : S.card ≤ P₁.card) :
      (B ∪ A ∪ C ∪ S).card ≤ P.card := by
    have := Finset.card_union_le B A
    have := Finset.card_union_le (B ∪ A) C
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨_, _, extra X cX, extra Y cY, (tr.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  simp only [← Finset.union_assoc]
  rw [pick_union xs _ X, pick_union ys _ Y]
  intro j hj
  simp only [I, Finset.mem_union] at hj ⊢
  tauto

private theorem carry_cert (n k q : ℕ) :
    Certified (reductionBody n k q (carryRand n k) carryM)
      (1 + (secAddGates n (k - 1) + n) + (4 * n + n * (n - 1) + iswGates n))
      (fun x y => 0 < n → y = conditionalSub q (xorSum x)) :=
  reduction_cert q carry_transfer

/-- The output shares of the linear reduction use valid wires. -/
theorem carryReduceQ_wellFormed (n k q : ℕ) : (carryReduceQ n k q).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (carry_cert n k q).buildOk

/-- Every declared port of the linear reduction is present. -/
theorem carryReduceQ_complete (n k q : ℕ) : (carryReduceQ n k q).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- For `n > 0` the linear reduction implements `conditionalSub q` on every word. -/
theorem carryReduceQ_implements (n k q : ℕ) (hn : 0 < n) :
    Implements ((carryReduceQ n k q).toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => conditionalSub q (s 0)) :=
  fun x ρ i => (carry_cert n k q).value x ρ i hn

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, reduce every decoded word below `2 * q`. -/
theorem carryReduceQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (carryReduceQ n k q).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < 2 * q) :
    (xorSum (((carryReduceQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      (xorSum (x 0)).toNat % q := by
  by_cases hn : n = 0
  · subst n
    simp
  exact (congrArg BitVec.toNat ((carry_cert n k q).value x ρ i (by omega))).trans
    (conditionalSub_toNat hq hk _ hx)

/-- The linear reduction satisfies SNI at full order. -/
theorem carryReduceQ_isSNI (n k q : ℕ) :
    IsSNI ((carryReduceQ n k q).toGadget (wordInterp k)) (n - 1) :=
  (carry_cert n k q).isSNI

/-- The linear reduction has PINI at each order. -/
theorem carryReduceQ_isPINI (n k q t : ℕ) :
    IsPINI ((carryReduceQ n k q).toGadget (wordInterp k)) t :=
  (carryReduceQ_isSNI n k q).isPINI_each_order t

/-- Uniform Boolean sharings give probing security for the linear reduction. -/
theorem carryReduceQ_isProbingSecure (n k q : ℕ) :
    IsProbingSecure ((carryReduceQ (n + 1) k q).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (carryReduceQ_isSNI (n + 1) k q).isProbingSecure (xorEncoding_isPrivate n k)

/-- For `k ≥ 2`, count the linear subtraction, including both constants. -/
theorem carryReduceQ_cost (n k q : ℕ) (hk : 2 ≤ k) :
    (carryReduceQ n k q).size = 3 * n ^ 2 * (k - 1) + 4 * n ^ 2 + 2 * n + 2 ∧
    (carryReduceQ n k q).randCount = (k + 1) * (n * (n - 1) / 2) := by
  have size := (carry_cert n k q).size
  rw [secAddGates_eq n (k - 1) (by omega), Nat.mul_sub n n 1, Nat.mul_one, ← pow_two] at size
  constructor
  · unfold carryReduceQ
    have := iswGates_add n
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · change secAddRand n (k - 1) + selectRand n = _
    rw [secAddRand_eq n (k - 1) (by omega), selectRand, ← Nat.add_mul,
      show k - 1 + 2 = k + 1 by omega]

/-- The outputs of the linear modular adder select valid wires. -/
theorem carryAddQ_wellFormed (n k q : ℕ) : (carryAddQ n k q).WellFormed := by
  unfold carryAddQ
  split
  · exact addQ_wellFormed n k q
  exact seqCircuit_wellFormed _ _ _ (carryReduceQ_wellFormed n k q)

/-- The linear modular adder has all declared ports. -/
theorem carryAddQ_complete (n k q : ℕ) : (carryAddQ n k q).Complete := by
  unfold carryAddQ
  split
  · exact addQ_complete n k q
  exact seqCircuit_complete _ _ _ (carryAdd_complete n k)

/-- For `n > 0` the linear variant applies `conditionalSub q` to the sum of any two words. -/
theorem carryAddQ_implements (n k q : ℕ) (hn : 0 < n) :
    Implements ((carryAddQ n k q).toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => conditionalSub q (s 0 + s 1)) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ, ite_eq_left h]
    exact addQ_implements n k q hn
  rw [carryAddQ, ite_eq_right h]
  exact seqCircuit_implements (c₂ := carryReduceQ n k q) (c₁ := carryAdd n k)
    (h := carryAdd_wellFormed n k) (wordInterp k) (f := fun s _ => s 0 + s 1)
    (g := fun s _ => conditionalSub q (s 0)) (encM := xorEncoding n k)
    (carryReduceQ_implements n k q hn) (carryAdd_implements n k)

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, compute the canonical sum of two XORs below `q`. -/
theorem carryAddQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 2 → Words n k) (ρ : Words (carryAddQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueOperands q x) :
    (xorSum (((carryAddQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q :=
  sum_correct (c := carryAddQ n k q) hq hk (carryAddQ_implements n k q) x ρ i hx

/-- SNI follows from the NI sum and the SNI reduction. -/
theorem carryAddQ_isSNI (n k q : ℕ) :
    IsSNI ((carryAddQ n k q).toGadget (wordInterp k)) (n - 1) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ, ite_eq_left h]
    exact addQ_isSNI n k q
  rw [carryAddQ, ite_eq_right h]
  exact seqCircuit_isSNI_of_refresh_after (wordInterp k)
    (readsRands_of_complete (carryReduceQ_complete n k q))
    (carryReduceQ_isSNI n k q) (carryAdd_isPINI n k _).isNI

/-- Linear modular addition has PINI at each order. -/
theorem carryAddQ_isPINI (n k q t : ℕ) :
    IsPINI ((carryAddQ n k q).toGadget (wordInterp k)) t := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [carryAddQ, ite_eq_left h]
    exact addQ_isPINI n k q t
  rw [carryAddQ, ite_eq_right h]
  exact seqCircuit_isPINI (wordInterp k) (readsRands_of_complete (carryReduceQ_complete n k q))
    (carryReduceQ_isPINI n k q t) (carryAdd_isPINI n k t)

/-- The linear variant protects uniform Boolean sharings up to full order. -/
theorem carryAddQ_isProbingSecure (n k q : ℕ) :
    IsProbingSecure ((carryAddQ (n + 1) k q).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (carryAddQ_isSNI (n + 1) k q).isProbingSecure (xorEncoding_isPrivate n k)

end Masking.PINIModQ
