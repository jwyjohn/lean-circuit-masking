/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskChecks
public import Masking.Explore.PINILimits.MaskCircuit

/-!
# Seven gates for a correct two-share 1-PINI B2A in XorMasks at width at least three

The gates may occur in any order consistent with their dependencies.
Only the values of the two mask gates are prescribed. The output positions
can select any program wires.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits PINIConv

variable {k : ℕ}

/-- One random word and only binary XOR, addition and subtraction. -/
def BinaryWord (c : A2BCircuit k) :=
  c.randCount = 1 ∧ c.countOps outsideBinary = 0

/-- The two shares masked by the same word occur at distinct gates. -/
def XorMasks (c : A2BCircuit k) :=
  BinaryWord c ∧ ∃ i j : Fin c.size, i ≠ j ∧
    (∀ a b r, c.program.trace (wordInterp k)
      (c.inputVec (fun _ => ![a,b]) (fun _ => r)) (.gate i) = a ^^^ r) ∧
    (∀ a b r, c.program.trace (wordInterp k)
      (c.inputVec (fun _ => ![a,b]) (fun _ => r)) (.gate j) = b ^^^ r)

/-- The masks of the conversion with a masked second output are its first two gates. -/
theorem goubinB2AOneRand_xorMasks (k : ℕ) : XorMasks (goubinB2AOneRand k) :=
  ⟨⟨rfl,rfl⟩,⟨0,by change 0 < 7; decide⟩,⟨1,by change 1 < 7; decide⟩,
    by intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h),
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩

/-- The masks of the conversion with a raw second output are its fifth and first gates. -/
theorem oneWordB2A_xorMasks (k : ℕ) : XorMasks (oneWordB2A k) :=
  ⟨⟨rfl,rfl⟩,⟨4,by change 4 < 7; decide⟩,⟨0,by change 0 < 7; decide⟩,
    by intro h; exact (by decide : (4 : ℕ) ≠ 0) (congrArg Fin.val h),
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩

private theorem seven (hk : 3 ≤ k) (d : Bool) (c : A2BCircuit k) (hm : XorMasks c)
    (hw : c.WellFormed)
    (hc : ∀ x t, TwoBits.join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = TwoBits.join (!d) (x 0 0) (x 0 1))
    (hs : IsPINI (c.toGadget (wordInterp k)) 1) : 7 ≤ c.size := by
  obtain ⟨⟨hr,hb⟩,i,j,hij,hi,hj⟩ := hm
  have ht := Lanes.masks_checked d
  rw [← Lanes.masks_map] at ht
  have h := Lanes.size_bound hk d Lanes.masks (List.subset_append_left _ _) ht
    c hw hr hb hc hs {i,j}
  rw [Finset.card_pair hij] at h
  apply h
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · refine ⟨fun s => s.1 ^^^ s.2.2, by simp [Lanes.masks], fun x y t => ?_⟩
    change (c.program.trace _ (c.inputVec (fun _ => ![x,y]) (fun _ => t))
      (.gate u)).setWidth 3 = _
    rw [hi]
    simp
  · obtain rfl := Finset.mem_singleton.mp hu
    refine ⟨fun s => s.2.1 ^^^ s.2.2, by simp [Lanes.masks], fun x y t => ?_⟩
    change (c.program.trace _ (c.inputVec (fun _ => ![x,y]) (fun _ => t))
      (.gate u)).setWidth 3 = _
    rw [hj]
    simp

/-- At width at least three a well-formed correct two-share 1-PINI B2A
in XorMasks needs at least seven gates. The security and correctness
hypotheses are part of the statement. -/
theorem seven_le_size_of_xorMasks_b2a (hk : 3 ≤ k) (c : A2BCircuit k)
    (hm : XorMasks c) (h : IsPINIB2A c) : 7 ≤ c.size := by
  refine seven hk false c hm h.1 ?_ h.2.2
  intro x t
  have he := h.2.1 x t 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at he
  exact he

/-- At width at least three a well-formed correct two-share 1-PINI A2B
in XorMasks needs at least seven gates. The security and correctness
hypotheses are part of the statement. -/
theorem seven_le_size_of_xorMasks_a2b (hk : 3 ≤ k) (c : A2BCircuit k)
    (hm : XorMasks c) (h : IsPINIA2B c) : 7 ≤ c.size :=
  seven hk true c hm h.1 (A2BCircuit.out_xor_out h.2.1) h.2.2

/-- At width at least three the minimum for well-formed correct two-share
1-PINI B2A in XorMasks is seven gates. -/
theorem isLeast_size_isPINI_b2a_xorMasks (hk : 3 ≤ k) :
    IsLeast {m : ℕ | ∃ c : A2BCircuit k, XorMasks c ∧ IsPINIB2A c ∧ c.size = m} 7 := by
  refine ⟨⟨_, goubinB2AOneRand_xorMasks k, ⟨?_, goubinB2AOneRand_implements k,
    goubinB2AOneRand_isPINI k 1⟩, goubinB2AOneRand_size k⟩, ?_⟩
  · exact MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k)
  · rintro _ ⟨c,hm,h,rfl⟩
    exact seven_le_size_of_xorMasks_b2a hk c hm h

end Masking.PINILimits
