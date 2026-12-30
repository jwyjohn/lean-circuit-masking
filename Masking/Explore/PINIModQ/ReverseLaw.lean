/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredReverse
public import Masking.Explore.New.Randomness

/-!
# Output distribution of the registered conversion

The negative masks parameterize the entire additive word fibre. The
registered and ordinary circuits then apply the same projection.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline

namespace RegReverse

variable {n k : ℕ}

private theorem first {Ω : Type} [DecidableEq Ω] (a b : ℕ) (f : Words a k → Ω) :
    SameDist (fun r => f (splitTape a b r).1) f :=
  (sameDist_comp_equiv (splitTape a b) (fun p => f p.1)).trans (sameDist_fst f)

/-- The tail of the interval conversion is the negative of the initial masks.
For each fixed input this gives the ordinary conversion's full word law. -/
theorem wordLaw (n k : ℕ) (x : Fin 1 → Words (n+1) k) :
    SameDist (fun r => ((robustRecB2A (n+1) k).toGadget (regInterp (wordInterp k))).output x r 0)
      (fun r => ((recB2A (n+1) k).toGadget (wordInterp k)).output x r 0) := by
  let s := xorSum (x 0)
  let e := (Equiv.neg (Words n k)).trans (addSharingEquiv n s).symm
  let f := fun a => (e a).val
  let b := (MaskedSum.intervalCore (n+1) k).stage.r + Product.pairs (n+1)
  have val (r : Words (n+b) k) :
      ((robustRecB2A (n+1) k).toGadget (regInterp (wordInterp k))).output x r 0 =
        f (splitTape n b r).1 := by
    let y : (addEncoding (n+1) (BitVec k)).Sharing s :=
      ⟨_, robustRecB2A_implements (n+1) k x r 0⟩
    change y.val = (e _).val
    apply congrArg Subtype.val
    apply (addSharingEquiv n s).injective
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    funext j
    exact congrFun ((MaskedSum.intervalConversion (n+1) k).output x r 0) j.succ
  have law := (isUniform_of_bijective e.bijective).sameDist
    (recB2A_isUniform_output (n+1) k (by omega) x)
  exact (show SameDist _ f from (funext val).symm ▸ first n b f).trans
    (law.comp Subtype.val)

end RegReverse

/-- At any fixed Boolean input the registered and ordinary output laws agree. -/
theorem robustB2AQ_sameDist (n k q : ℕ) (hd : q ∣ 2^k)
    (x : Fin 1 → Words (n+1) k) :
    SameDist (fun r => ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k))).output x r 0)
      (fun r => ((b2aQ (n+1) k q).toGadget (wordInterp k)).output x r 0) := by
  let a := robustRecB2A (n+1) k
  let b := recB2A (n+1) k
  let f := fun (y : Words (n+1) k) j => y j &&& RegReverse.bits k q
  have left (r : Words (robustB2AQ (n+1) k q).randCount k) :
      ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k))).output x r 0 =
        f ((a.toGadget (regInterp (wordInterp k))).output x (splitTape a.randCount 0 r).1 0) :=
    funext (robustB2AQ_output _ _ _ x r 0)
  have right (r : Words (b2aQ (n+1) k q).randCount k) :
      ((b2aQ (n+1) k q).toGadget (wordInterp k)).output x r 0 =
        f ((b.toGadget (wordInterp k)).output x (splitTape b.randCount 0 r).1 0) := by
    unfold b2aQ at r ⊢
    rw [seq_output, Gadget.output_comp]
    funext j
    apply BitVec.eq_of_toNat_eq
    rw [lowShares_toNat hd]
    unfold f
    rw [RegReverse.low (Nat.le_of_dvd (by positivity) hd), RegReverse.binary hd]
    rfl
  rw [funext left, funext right]
  apply (RegReverse.first a.randCount 0
    (fun r => f ((a.toGadget (regInterp (wordInterp k))).output x r 0))).trans
  exact ((RegReverse.wordLaw n k x).comp f).trans
    (RegReverse.first b.randCount 0 (fun r => f ((b.toGadget (wordInterp k)).output x r 0))).symm

/-- Each canonical tuple of the reduced secret has the same probability. -/
theorem robustB2AQ_uniform (n k q : ℕ) [NeZero q] (hd : q ∣ 2^k)
    (x : Fin 1 → Words (n+1) k) :
    CanonicalOutput ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k))) x
      ((xorSum (x 0)).toNat : ZMod q) :=
  (robustB2AQ_sameDist n k q hd x).trans (b2aQ_uniform _ _ _ (by omega) hd x)

end Masking.PINIModQ
