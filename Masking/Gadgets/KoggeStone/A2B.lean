/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.KoggeStone.Blocks
public import Masking.Gadgets.KoggeStone.NonInterference
public import Masking.Gadgets.Goubin
public import Masking.Complexity.Asymptotics

/-!
# First-order arithmetic to Boolean conversion with logarithmic cost: the results

The circuit is `Masking.ksA2B`. The file `Masking.Gadgets.KoggeStone.Circuit` gives the circuit
and its source. **The circuit is a reconstruction. It was not compared with the paper of Coron,
Großschädl, Tibouchi, and Vadnala (FSE 2015).**

## Main statements

* `Masking.ksA2B_implements`: correctness for each word size.
* `Masking.ksA2B_size`: the cost is `28 * ksRounds k - 3` gates.
* `Masking.ksA2B_size_isBigOAtTop`, `Masking.ksA2B_size_isThetaAtTop`: the cost is `O(log k)`, and
  this order is exact for this circuit.
* `Masking.ksA2B_size_lt_goubinA2B_size`: fewer gates than Goubin's conversion for `k ≥ 27`.
* `Masking.ksA2B_isProbingSecure`: first-order probing security for each word size.
* `Masking.ksA2B_not_isNI`: the circuit is not non-interfering for two or more bits. The reason is
  the output share `(A + r) ⊕ r`, as in Goubin's conversion.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-- The complete program: outputs, cost, and the values of all wires. -/
theorem KS.run_body (k : ℕ) :
    ∃ x z, (ksA2BBody k).run' = ([[x, 1]], z) ∧ z.size = 28 * ksRounds k - 3 ∧
      countOps z.program (fun op => !op.IsXorAffine) = 8 * ksRounds k - 2 ∧
      z.ok = true ∧ z.nextRand = 3 ∧ KS.Has z x (fun a b _ _ _ => (a + b) ^^^ b) ∧
      ∀ i < 1 * 2 + 3 + z.size,
        KS.OneShare (fun a b s t u => Word.valAt z (KS.vec a b s t u) i) ∨
        ∀ a b s t u, Word.valAt z (KS.vec a b s t u) i = (a + b) ^^^ b := by
  obtain ⟨n, hn⟩ : ∃ n, ksRounds k = n + 1 := ⟨ksRounds k - 1, by have := one_le_ksRounds k; omega⟩
  have hk : k ≤ 2 ^ (n + 1) + 1 := hn ▸ le_two_pow_ksRounds k
  obtain ⟨z₁, e₁, h₁⟩ := Word.run_rand (BuildState.empty (wordSignature k) (1 * 2 + 3)) 2
  obtain ⟨z₂, e₂, h₂⟩ := Word.run_rand z₁ 2
  obtain ⟨z₃, e₃, h₃⟩ := Word.run_rand z₂ 2
  have r₁ : z₁.nextRand = 1 := h₁.rand
  have r₂ : z₂.nextRand = 2 := by rw [h₂.rand, r₁]
  rw [r₁] at e₂
  rw [r₂] at e₃
  have h₁₃ := (h₁.trans h₂).trans h₃
  obtain ⟨o₄, z₄, e₄, h₄, g₄, vp₄, vg₄⟩ := KS.run_init (KS.good_of_size_zero z₃ h₁₃.size)
  obtain ⟨o₅, z₅, e₅, h₅, g₅, vp₅, vg₅⟩ := KS.run_loop n 0 g₄ vp₄ vg₄
  simp only [Nat.zero_add] at vp₅ vg₅
  obtain ⟨x, z, e, h, hx, hw⟩ := KS.run_final n hk g₅ vp₅ vg₅
  have ha := ((h₁₃.trans h₄).trans h₅).trans h
  refine ⟨x, z, ?_, ?_, ?_, ha.ok, ha.rand, hx, hw⟩
  · unfold ksA2BBody BuildM.run'
    rw [hn, Nat.add_sub_cancel]
    exact KS.bind_eq e₁ <| KS.bind_eq e₂ <| KS.bind_eq e₃ <| KS.bind_eq e₄ <| KS.bind_eq e₅ <|
      KS.bind_eq e rfl
  · have e := ha.size
    rw [show (BuildState.empty (wordSignature k) (1 * 2 + 3)).size = 0 from rfl] at e
    omega
  · have e := ha.cost
    rw [show countOps (BuildState.empty (wordSignature k) (1 * 2 + 3)).program
      (fun op => !op.IsXorAffine) = 0 from rfl] at e
    omega

/-! ### Cost -/

/-- The builder finds no error. -/
theorem ksA2B_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 3 (ksA2BBody k) = true := by
  obtain ⟨x, z, e, _, _, ok, rand, hx, _⟩ := KS.run_body k
  apply Word.buildOk_single e ok rand _ rfl
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact hx.lt
  · exact (KS.has_b z).lt

private theorem size_eq {body : BuildM (wordSignature k) (1 * 2 + 3) (List (List WireId))}
    {ys : List (List WireId)} {z : KS.St k} (e : body.run' = (ys, z)) :
    (MaskedCircuit.build 1 2 2 1 3 body).size = z.size := congrArg (fun p => p.2.size) e

private theorem count_eq {body : BuildM (wordSignature k) (1 * 2 + 3) (List (List WireId))}
    {ys : List (List WireId)} {z : KS.St k} (e : body.run' = (ys, z)) :
    (MaskedCircuit.build 1 2 2 1 3 body).xorNonlinearCount =
      countOps z.program (fun op => !op.IsXorAffine) :=
  congrArg (fun p : List (List WireId) × KS.St k =>
    countOps p.2.program (fun op => !op.IsXorAffine)) e

/-- The cost is `28 * ksRounds k - 3` gates, with `ksRounds k = max ⌈log2 (k - 1)⌉ 1`. -/
theorem ksA2B_size (k : ℕ) : (ksA2B k).size = 28 * ksRounds k - 3 := by
  obtain ⟨x, z, e, h, _⟩ := KS.run_body k
  exact (size_eq e).trans h

/-- The number of AND gates is `8 * ksRounds k - 2`. -/
theorem ksA2B_xorNonlinearCount (k : ℕ) : (ksA2B k).xorNonlinearCount = 8 * ksRounds k - 2 := by
  obtain ⟨x, z, e, _, h, _⟩ := KS.run_body k
  exact (count_eq e).trans h

/-- The cost of the conversion is `O(log k)`. -/
theorem ksA2B_size_isBigOAtTop :
    IsBigOAtTop (fun k => (ksA2B k).size) (fun k => Nat.log 2 k) := by
  refine (isBigOAtTop_iff _ _).mpr ⟨56, 2, fun k hk => ?_⟩
  have := ksRounds_le k hk
  rw [ksA2B_size]
  omega

/-- The cost of the conversion has the exact order `log k`. This is a statement about this
circuit. It is not a lower bound for other circuits. -/
theorem ksA2B_size_isThetaAtTop :
    IsThetaAtTop (fun k => (ksA2B k).size) (fun k => Nat.log 2 k) := by
  refine (isThetaAtTop_iff _ _).mpr ⟨ksA2B_size_isBigOAtTop,
    (isBigOAtTop_iff _ _).mpr ⟨1, 0, fun k _ => ?_⟩⟩
  have := log_le_ksRounds k
  have := one_le_ksRounds k
  rw [ksA2B_size]
  omega

/-- For 27 or more bits, the conversion has fewer gates than Goubin's conversion. The two
circuits use different numbers of random words: three words here, one word for Goubin. -/
theorem ksA2B_size_lt_goubinA2B_size (k : ℕ) (hk : 27 ≤ k) :
    (ksA2B k).size < (goubinA2B k).size := by
  rw [ksA2B_size, goubinA2B_size k (by omega)]
  have hr (n : ℕ) (hn : 5 ≤ n) : 28 * (n + 1) ≤ 5 * 2 ^ n + 8 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      rw [pow_succ]
      omega
  by_cases h : ksRounds k ≤ 5
  · omega
  · obtain ⟨n, hn⟩ : ∃ n, ksRounds k = n + 1 := ⟨ksRounds k - 1, by omega⟩
    have hp : 2 ^ n < k - 1 := by
      apply Nat.pow_lt_of_lt_clog
      unfold ksRounds at hn h
      omega
    have := hr n (by omega)
    omega

/-! ### Correctness and security -/

/-- The value of the output shares. The random words have no effect on them. -/
theorem ksA2B_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 3 → BitVec k) :
    ((ksA2B k).toGadget (wordInterp k)).output x ρ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  obtain ⟨w, z, e, _, _, _, _, hw, _⟩ := KS.run_body k
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, KS.inputs_eq_vec, hw.val, (KS.has_b z).val]
  rfl

/-- Correctness: the conversion keeps the secret. -/
theorem ksA2B_implements (k : ℕ) :
    Implements ((ksA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, ksA2B_output k x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- The conversion with the Kogge-Stone recursion is first-order probing secure for each word
size. -/
theorem ksA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((ksA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply KS.isProbingSecure_of_wires (ksA2BBody k)
  obtain ⟨x, z, e, _, _, _, _, _, h⟩ := KS.run_body k
  rw [e]
  exact h

/-- The conversion is not non-interfering for two or more bits: the output share `x'` has the
fixed value `(A + r) ⊕ r`, and this value uses the two input shares. -/
theorem ksA2B_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((ksA2B k).toGadget (wordInterp k)) 1 :=
  have : Nonempty (Fin (ksA2B k).randCount → BitVec k) := ⟨fun _ => 0⟩
  not_isNI_one_of_a2b_output _ hk fun x ρ => congrFun (ksA2B_output k x ρ) 0

end Masking
