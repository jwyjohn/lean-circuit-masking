/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.Refresh.Randomness
import Masking.LowerBounds.Refresh.FixedProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The lower bound is exact for three shares

`Masking.refreshThree k` is the refresh
`y₀ = x₀ ⊕ r₀`, `y₁ = x₁ ⊕ r₁`, `y₂ = x₂ ⊕ (r₀ ⊕ r₁)`.
The circuit computes `r₀ ⊕ r₁` first. It uses 2 random words and 4 gates.
It is 2-SNI for each word size (`Masking.refreshThree_isSNI`).
Thus, for words with `k ≥ 1` bits, the smallest number of random words of a 2-SNI refresh with three
shares is 2 (`Masking.sniComplexity_xorRefresh_three`). For `k = 0` the smallest number is 0.

`Masking.refreshMasks 3 k` has the same output shares. The difference is the grouping of the XOR
operations for `y₂`: it computes `(x₂ ⊕ r₀) ⊕ r₁`. The grouping decides which intermediate wire a
probe can read: `r₀ ⊕ r₁` here, and `x₂ ⊕ r₀` there. For `k ≥ 1`, `refreshMasks 3 k` is not 2-SNI
(`Masking.refreshMasks_three_not_isSNI`). This comparison does not say that the gate `r₀ ⊕ r₁` must
come before the gates of `y₀` and `y₁`. These gates do not use its result.

The research notes of this project give the paper on Hardware Private Circuits (Cassiers,
Grégoire, Levi, Standaert) as the source of this gadget. The formulas come from the notes. They
were not compared with the paper. The proof is a proof of this project.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits FixedProgram

/-- The program of the refresh with three shares and two random words. It computes the third
mask `r₀ ⊕ r₁` before it uses a share. -/
def refreshThreeBody (k : ℕ) : BuildM (wordSignature k) (1 * 3 + 2) (List (List WireId)) := do
  let r₀ ← freshRand (randId 1 3 0)
  let r₁ ← freshRand (randId 1 3 0)
  let m ← Word.xor r₀ r₁
  let y₀ ← Word.xor (shareId 3 0 0) r₀
  let y₁ ← Word.xor (shareId 3 0 1) r₁
  let y₂ ← Word.xor (shareId 3 0 2) m
  pure [[y₀, y₁, y₂]]

/-- The refresh with three shares and two random words. -/
def refreshThree (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 2 (refreshThreeBody k)

theorem refreshThree_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 3 3 1 2 (refreshThreeBody k) = true := rfl

/-- The cost is 4 gates. -/
theorem refreshThree_size (k : ℕ) : (refreshThree k).size = 4 := rfl

/-- The refresh uses 2 random words. -/
theorem refreshThree_randCount (k : ℕ) : (refreshThree k).randCount = 2 := rfl

variable {k : ℕ}

/-- The values of all wires. The identifiers 0 to 2 are the input shares, 3 and 4 are the random
words, 5 is the third mask, and 6 to 8 are the output shares. -/
private def threeValues (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 2 → BitVec k) :
    List (BitVec k) :=
  [x 0 0, x 0 1, x 0 2, ρ 0, ρ 1, ρ 0 ^^^ ρ 1, x 0 0 ^^^ ρ 0, x 0 1 ^^^ ρ 1,
    x 0 2 ^^^ (ρ 0 ^^^ ρ 1)]

private theorem three_values (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 2 → BitVec k) :
    Values (refreshThreeBody k).run'.2 (Word.inputs x ρ) (threeValues x ρ) := by
  let s := (freshRand (σ := wordSignature k) 3
    (freshRand (σ := wordSignature k) 3 (BuildState.empty _ 5)).2).2
  have h : Values s (Word.inputs x ρ) [x 0 0, x 0 1, x 0 2, ρ 0, ρ 1] := by
    refine ⟨rfl, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact Word.valAt_share s x ρ 0 0
    · exact Word.valAt_share s x ρ 0 1
    · exact Word.valAt_share s x ρ 0 2
    · exact Word.valAt_rand s x ρ 0
    · exact Word.valAt_rand s x ρ 1
  have h := h.gate .xor [3, 4] rfl (by simp)
  have h := h.gate .xor [0, 3] rfl (by simp)
  have h := h.gate .xor [1, 4] rfl (by simp)
  exact h.gate .xor [2, 5] rfl (by simp)

/-- The output shares of `refreshThree`. -/
theorem refreshThree_output (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 2 → BitVec k) :
    ((refreshThree k).toGadget (wordInterp k)).output x ρ 0 =
      ![x 0 0 ^^^ ρ 0, x 0 1 ^^^ ρ 1, x 0 2 ^^^ (ρ 0 ^^^ ρ 1)] := by
  apply List.ofFn_injective
  exact output_eq (o := 3) (three_values x ρ) (ys := [6, 7, 8]) rfl rfl (by simp [threeValues])

/-- Correctness: the refresh keeps the secret. -/
theorem refreshThree_implements (k : ℕ) :
    Implements ((refreshThree k).toGadget (wordInterp k)) (xorEncoding 3 k) (xorEncoding 3 k)
      (fun s => s) := by
  intro x ρ l
  change Fin 2 → BitVec k at ρ
  obtain rfl : l = 0 := Subsingleton.elim _ _
  refine (congrArg xorSum (refreshThree_output x ρ)).trans ?_
  change _ = xorSum (x 0)
  rw [xorSum_three, xorSum_three]
  change x 0 0 ^^^ ρ 0 ^^^ (x 0 1 ^^^ ρ 1 ^^^ (x 0 2 ^^^ (ρ 0 ^^^ ρ 1))) = _
  have h : x 0 0 ^^^ ρ 0 ^^^ (x 0 1 ^^^ ρ 1 ^^^ (x 0 2 ^^^ (ρ 0 ^^^ ρ 1))) =
      x 0 0 ^^^ (x 0 1 ^^^ x 0 2) ^^^ ((ρ 0 ^^^ ρ 0) ^^^ (ρ 1 ^^^ ρ 1)) := by ac_rfl
  rw [h]
  simp

/-! ### The refresh is 2-SNI -/

/-- Mask differences for the free index `p`. The three differences add to zero. -/
private theorem exists_mask_diff (p : Fin 3) (δ : Fin 3 → BitVec k) :
    ∃ d : Fin 3 → BitVec k, d 0 ^^^ d 1 = d 2 ∧ ∀ j, j ≠ p → d j = δ j := by
  fin_cases p
  · refine ⟨![δ 1 ^^^ δ 2, δ 1, δ 2], ?_, fun j hj => ?_⟩
    · change δ 1 ^^^ δ 2 ^^^ δ 1 = δ 2
      rw [BitVec.xor_comm (δ 1), BitVec.xor_assoc]
      simp
    · fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  · refine ⟨![δ 0, δ 0 ^^^ δ 2, δ 2], ?_, fun j hj => ?_⟩
    · change δ 0 ^^^ (δ 0 ^^^ δ 2) = δ 2
      rw [← BitVec.xor_assoc]
      simp
    · fin_cases j
      · rfl
      · exact absurd rfl hj
      · rfl
  · refine ⟨![δ 0, δ 1, δ 0 ^^^ δ 1], rfl, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hj

/-- The share index of each wire identifier. -/
private def threeLabel (a : WireId) : Fin 3 := [0, 1, 2, 0, 1, 2, 0, 1, 2].getD a 0

/-- The change of the randomness for the mask differences `d`. -/
private def threeShift (d : Fin 3 → BitVec k) : Equiv.Perm (Fin 2 → BitVec k) :=
  Function.Involutive.toPerm (fun ρ i => ρ i ^^^ d i.castSucc) fun ρ => by
    funext i
    simp [BitVec.xor_assoc]

/-- The three masks after the change of the randomness. -/
private theorem threeShift_eq {d : Fin 3 → BitVec k} (hd : d 0 ^^^ d 1 = d 2)
    (ρ : Fin 2 → BitVec k) :
    threeShift d ρ 0 = ρ 0 ^^^ d 0 ∧ threeShift d ρ 1 = ρ 1 ^^^ d 1 ∧
      threeShift d ρ 0 ^^^ threeShift d ρ 1 = ρ 0 ^^^ ρ 1 ^^^ d 2 := by
  refine ⟨rfl, rfl, ?_⟩
  change ρ 0 ^^^ d 0 ^^^ (ρ 1 ^^^ d 1) = _
  rw [← hd]
  ac_rfl

private theorem three_wire {d : Fin 3 → BitVec k} (hd : d 0 ^^^ d 1 = d 2)
    (x x' : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 2 → BitVec k) (a : WireId) (ha : a < 9)
    (hx : x 0 (threeLabel a) = x' 0 (threeLabel a)) (hz : d (threeLabel a) = 0) :
    (threeValues x' (threeShift d ρ)).getD a 0 = (threeValues x ρ).getD a 0 := by
  obtain ⟨e₀, e₁, e₂⟩ := threeShift_eq hd ρ
  unfold threeValues
  rw [e₂, e₀, e₁]
  interval_cases a
  · exact hx.symm
  · exact hx.symm
  · exact hx.symm
  · change ρ 0 ^^^ d 0 = ρ 0
    simp [show d 0 = 0 from hz]
  · change ρ 1 ^^^ d 1 = ρ 1
    simp [show d 1 = 0 from hz]
  · change ρ 0 ^^^ ρ 1 ^^^ d 2 = ρ 0 ^^^ ρ 1
    simp [show d 2 = 0 from hz]
  · change x' 0 0 ^^^ (ρ 0 ^^^ d 0) = x 0 0 ^^^ ρ 0
    simp [show d 0 = 0 from hz, show x 0 0 = x' 0 0 from hx]
  · change x' 0 1 ^^^ (ρ 1 ^^^ d 1) = x 0 1 ^^^ ρ 1
    simp [show d 1 = 0 from hz, show x 0 1 = x' 0 1 from hx]
  · change x' 0 2 ^^^ (ρ 0 ^^^ ρ 1 ^^^ d 2) = x 0 2 ^^^ (ρ 0 ^^^ ρ 1)
    simp [show d 2 = 0 from hz, show x 0 2 = x' 0 2 from hx]

private theorem unmask (a b r : BitVec k) : b ^^^ (r ^^^ (a ^^^ b)) = a ^^^ r := by
  have h : b ^^^ (r ^^^ (a ^^^ b)) = a ^^^ r ^^^ (b ^^^ b) := by ac_rfl
  rw [h]
  simp

private theorem three_output {d : Fin 3 → BitVec k} (hd : d 0 ^^^ d 1 = d 2)
    (x x' : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 2 → BitVec k) (j : Fin 3)
    (hj : d j = x 0 j ^^^ x' 0 j) :
    ((refreshThree k).toGadget (wordInterp k)).output x' (threeShift d ρ) 0 j =
      ((refreshThree k).toGadget (wordInterp k)).output x ρ 0 j := by
  rw [refreshThree_output, refreshThree_output]
  obtain ⟨e₀, e₁, e₂⟩ := threeShift_eq hd ρ
  rw [e₂, e₀, e₁]
  fin_cases j
  · change x' 0 0 ^^^ (ρ 0 ^^^ d 0) = x 0 0 ^^^ ρ 0
    rw [show d 0 = _ from hj]
    exact unmask _ _ _
  · change x' 0 1 ^^^ (ρ 1 ^^^ d 1) = x 0 1 ^^^ ρ 1
    rw [show d 1 = _ from hj]
    exact unmask _ _ _
  · change x' 0 2 ^^^ (ρ 0 ^^^ ρ 1 ^^^ d 2) = x 0 2 ^^^ (ρ 0 ^^^ ρ 1)
    rw [show d 2 = _ from hj]
    exact unmask _ _ _

/-- **The refresh with three shares and two random words is 2-SNI** for each word size. -/
theorem refreshThree_isSNI (k : ℕ) :
    IsSNI ((refreshThree k).toGadget (wordInterp k)) 2 := by
  let label : Option (Wire (refreshThree k).inputCount (refreshThree k).size) → Fin 3 :=
    fun w => w.elim 0 fun w => threeLabel (Wire.toId w)
  refine isSNI_of_labels _ label fun p x x' => ?_
  obtain ⟨d, hd, hdp⟩ := exists_mask_diff p fun j => x 0 j ^^^ x' 0 j
  refine ⟨threeShift d, fun ρ => ⟨?_, fun j hj => three_output hd x x' ρ j (hdp j hj)⟩⟩
  rintro (_ | w) hp hx
  · rfl
  · have hz : d (threeLabel (Wire.toId w)) = 0 := by
      have hx : x 0 (threeLabel (Wire.toId w)) = x' 0 (threeLabel (Wire.toId w)) := hx
      refine (hdp _ hp).trans ?_
      change x 0 (threeLabel (Wire.toId w)) ^^^ x' 0 (threeLabel (Wire.toId w)) = 0
      rw [hx]
      simp
    have h := wire_eq (o := 3) (three_values x ρ) w
    have h' := wire_eq (o := 3) (three_values x' (threeShift d ρ)) w
    exact h'.2.trans ((three_wire hd x x' ρ _ h.1 hx hz).trans h.2.symm)

/-- **The lower bound is exact for three shares.** For words with `k ≥ 1` bits, the smallest number
of random words of a 2-SNI refresh with three shares is 2. -/
theorem sniComplexity_xorRefresh_three (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 3 k) (xorEncoding 3 k)
        (fun s => s) 2 (fun c => c.randCount) = 2 :=
  le_antisymm
    (sniComplexity_le (cost := fun c => c.randCount) (c := refreshThree k) _ _ _ _
      ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (refreshThree_buildOk k),
        refreshThree_implements k, refreshThree_isSNI k⟩)
    (le_sniComplexity_xorRefresh 3 k hk)

end Masking
