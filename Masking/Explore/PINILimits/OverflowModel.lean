/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OverflowCells

/-!
# The carry layers of the four-bit circuit

The fourth layer uses the majority sharing and the second carry
sharing at both endpoints. The first carry at the local position
enters the output share.
-/

@[expose] public section

namespace Masking.PINILimits.Overflow

open Layers Packing

/-- The original word with the first correction. -/
abbrev Mid := BitVec 4 × H

/-- The local data for the last layer. -/
abbrev Full := State (BitVec 4) H

/-- The part visible to a neighbouring cell in the last layer. -/
abbrev Near := BitVec 4 × H × H

/-- Omit the low correction when sending a value to the preceding position. -/
def project (x : Full) : Near := (x.1.1,x.2)

/-- The input low bit in position three. -/
def lowBit (x : BitVec 4) : H :=
  ⟨x <<< 3,(by decide : ∀ a : BitVec 4, a <<< 3 = 0 ∨ a <<< 3 = 8) x⟩

/-- An input column in position three, optionally corrected. -/
def col (j : Nat) (d : Bool) (x : Mid) : H :=
  let a : H := ⟨(x.1 <<< j) &&& 8, (by decide : ∀ a : BitVec 4,
    a &&& 8 = 0 ∨ a &&& 8 = 8) _⟩
  if d then a else plus a x.2

/-- Share the first carry by three adjacent products. -/
def low : Acc (BitVec 4) (BitVec 4) := start.prod lowBit lowBit

/-- An extra sharing of the majority of the middle arithmetic column. -/
def majority (d : Bool) : Acc Mid Mid := start.prod (col 2 d) (col 2 d)

variable {X Y : Type}

/-- Masked carry step with an incoming low bit at each position. -/
def next (a b l : X → H) (u v : Y → H) : Acc X Y :=
  ((start.prod b u).prod a v).add (fun x _ => times (a x) (l x))

/-- The observations of the carry step. -/
def nextList (a b l : X → H) (u v : Y → H) : List (Obs X Y) :=
  start.steps b u ++ (start.prod b u).steps a v ++
    [own (fun x => (a x).val &&& (l x).val),(next a b l u v).obs (fun _ z => z.val)]

/-- The low bit of the second carry. -/
def middle (d : Bool) : Acc Mid Mid :=
  next (col 2 d) (col 2 (!d)) Prod.snd (col 2 d) Prod.snd

/-- The three preliminary layers use independent tapes. Both middle layers
read the state produced by the first layer. -/
def layers (d : Bool) : Data (BitVec 4) H (BitVec 2) mask :=
  ⟨low.share,(majority d).share,(middle d).share,independent,
    low.fresh,(majority d).fresh,(middle d).fresh⟩

/-- Column two at the remote position. -/
def remote (d : Bool) (x : Near) := col 1 d (x.1,x.2.2)

/-- Column two at the local position. -/
def here (d : Bool) (x : Full) := remote d (project x)

/-- Carry before the high bit of the second carry is added. -/
def partialCarry (d : Bool) : Acc Full Near :=
  next (here d) (here (!d)) (fun x => x.2.2) (remote d) (fun x => x.2.2)

/-- Include the two off-diagonal products of the overflow term. -/
def crossed (d : Bool) : Acc Full Near :=
  ((partialCarry d).prod (fun x => x.2.1) (fun y => y.2.2)).prod
    (fun x => x.2.2) (fun y => y.2.1)

/-- Include the diagonal product and the majority. -/
def lastBit (d : Bool) : Acc Full Near :=
  ((crossed d).add (fun x _ => times x.2.1 x.2.2)).add (fun x _ => x.2.1)

/-- Observations in the last cell. -/
def lastList (d : Bool) : List (Obs Full Near) :=
  nextList (here d) (here (!d)) (fun x => x.2.2) (remote d) (fun x => x.2.2) ++
    (partialCarry d).steps (fun x => x.2.1) (fun y => y.2.2) ++
    ((partialCarry d).prod (fun x => x.2.1) (fun y => y.2.2)).steps
      (fun x => x.2.2) (fun y => y.2.1) ++
    [own (fun x => x.2.1.val &&& x.2.2.val),
     ((crossed d).add (fun x _ => times x.2.1 x.2.2)).obs (fun _ z => z.val),
     (lastBit d).obs (fun _ z => z.val)]

/-- The first two corrections at their final positions. -/
def lowerWord (x : Full) :=
  (x.1.1 ^^^ (x.1.2.val >>> 2)) ^^^ (x.2.2.val >>> 1)

/-- The final correction is already in position three. -/
def answer (d : Bool) : Obs Full Near :=
  (lastBit d).obs (fun x z => lowerWord x ^^^ z.val)

/-- The word at each output on the four abstract tapes. -/
def result (d : Bool) (i : Fin 3) := (layers d).endWire ((answer d).wire project i)

/-- The fourth layer ignores the low correction of its neighbour. -/
theorem local_last (a : Obs Full Near) (i : Fin 3) :
    Data.Local i (a.wire project i) := by
  intro x y hi hj hk r
  simp only [Obs.wire,project,hi,hj,hk]

/-- Every observation of the final cell permits either raw probe. -/
theorem last_allowed (d : Bool) (a : Obs Full Near) (i : Fin 3) :
    (layers d).Allowed ((layers d).endWire (a.wire project i)) :=
  .inr (.inr ⟨i,(layers d).finalCell (a.cell project i) (local_last a i)⟩)

/-- The complete simulation for the observation classes and the outputs. -/
theorem valid (d : Bool) : Valid (V := BitVec 4) (layers d).Allowed (result d) :=
  (layers d).valid (o := (answer d).wire project)
    ((answer d).cell project) (local_last (answer d))

end Masking.PINILimits.Overflow
