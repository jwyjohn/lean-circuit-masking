/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RoundTrips
import Masking.Tools.FastCheck.Decide

/-!
# Two compositions with the fold and the tree
-/

namespace Masking.PINIModQ

open PINIConv

example (n : ℕ) :
    let a := (recA2BQ n 13 3329).toGadget (wordInterp 13)
    let b := residueB2A n 13 3329
    RoundTrips 3329 (a.comp b) (b.comp a) :=
  (residue_roundTrips n 13 3329 (by decide)).2

example (n : ℕ) :
    let a := (recA2BQ n 24 8380417).toGadget (wordInterp 24)
    let b := residueB2A n 24 8380417
    RoundTrips 8380417 (a.comp b) (b.comp a) :=
  (residue_roundTrips n 24 8380417 (by decide)).2

private def checkTrips {k : ℕ} (q : ℕ) (c : Rec.Circuit 2 k)
    {R W : Type} (b : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) (r : R) : Bool :=
  let a := c.toGadget (wordInterp k)
  let tape := fun j : Fin c.randCount => BitVec.ofNat k (j.val + 2)
  (List.range q).all fun s => (List.range q).all fun m =>
    let x := ![BitVec.ofNat k m, BitVec.ofNat k s]
    let y := ![x 0 ^^^ x 1, x 0]
    let u := (b.comp a).output (fun _ => x) (tape, r) 0
    let v := (a.comp b).output (fun _ => y) (r, tape) 0
    (u 0).toNat < q && (u 1).toNat < q &&
      ((u 0).toNat + (u 1).toNat) % q == (m + s) % q && (xorSum v).toNat == s

#guard [a2bQ 2 3 3, recA2BQ 2 3 3].all fun c =>
  checkTrips 3 c (residueB2A 2 3 3) fun j => j.val
#guard [a2bQ 2 3 4, recA2BQ 2 3 4].all fun c =>
  checkTrips 4 c ((b2aQ 2 3 4).toGadget (wordInterp 3)) fun j => BitVec.ofNat 3 j.val

example (n : ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ¬ ∃ c : Rec.Circuit (n + 2) 13, c.WellFormed ∧ c.Complete ∧
      CorrectB2AQ 3329 (c.toGadget (wordInterp 13)) ∧ IsPINI (c.toGadget (wordInterp 13)) t := by
  rw [exists_pini_b2aQ_iff _ _ _ _ (by decide) (by decide) ht]
  decide

example (n : ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ¬ ∃ c : Rec.Circuit (n + 2) 24, c.WellFormed ∧ c.Complete ∧
      CorrectB2AQ 8380417 (c.toGadget (wordInterp 24)) ∧ IsPINI (c.toGadget (wordInterp 24)) t := by
  rw [exists_pini_b2aQ_iff _ _ _ _ (by decide) (by decide) ht]
  decide

end Masking.PINIModQ
