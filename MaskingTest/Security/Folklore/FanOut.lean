/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the fan-out statements in `Masking.Security.Folklore`

Each check examines all probe sets with one element or with at most two elements.
The compiler evaluates each check. A check is not a proof in the kernel.
The checks do not use the theorems of `Masking.Security.Folklore`.

This file is not a part of the default build. Use `lake build MaskingTest.Security.Folklore.FanOut`.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-- The observation on `P` has the same distribution for the secrets 0 and 1. For one bit, these
are all secrets. -/
def secureSet {κ R W : Type} {n nO : Nat} [Fintype R] [DecidableEq W]
    (G : Gadget Unit κ n nO (BitVec 1) R W) (P : Finset W) : Bool :=
  decide (SameDist
    (fun p : ((i : Unit) → (xorEncoding n 1).Sharing 0) × R =>
      G.obs P (fun i => (p.1 i).1) p.2)
    (fun p : ((i : Unit) → (xorEncoding n 1).Sharing 1) × R =>
      G.obs P (fun i => (p.1 i).1) p.2))

/-- Probing security for each probe set with one element. -/
def secureOne {κ R W : Type} {n nO : Nat} [Fintype R] [Fintype W] [DecidableEq W]
    (G : Gadget Unit κ n nO (BitVec 1) R W) : Bool :=
  decide (∀ w : W, secureSet G {w} = true)

/-- Probing security for each probe set with one or two elements. -/
def secureTwo {κ R W : Type} {n nO : Nat} [Fintype R] [Fintype W] [DecidableEq W]
    (G : Gadget Unit κ n nO (BitVec 1) R W) : Bool :=
  decide (∀ w w' : W, secureSet G {w, w'} = true)

/-- The ISW multiplication on bits with the same sharing on its two inputs. -/
abbrev iswSquare (n : Nat) := (gadget 1 (iswMul n 1)).mapInputs fun _ => ()

/-- The linear instance on bits with the same sharing on its two inputs. -/
abbrev linearReuse (n : Nat) := (permXor n 1 Fin.revPerm).mapInputs fun _ => ()

-- Two shares: `2 * t < 2` is false for the order 1.
#guard !decide (IsProbingSecure ((domAnd.toGadget boolInterp).mapInputs fun _ => ())
  (boolEncoding 2) 1)
#guard !secureOne (iswSquare 2)
#guard !secureOne (linearReuse 2)
-- Three shares: `2 * t < 3` is true for the order 1 and false for the order 2.
#guard secureOne (iswSquare 3)
#guard !secureTwo (iswSquare 3)
#guard secureOne (linearReuse 3)
#guard !secureTwo (linearReuse 3)
-- Four shares: `2 * t < 4` is true for the order 1 and false for the order 2.
#guard secureOne (linearReuse 4)
#guard !secureTwo (linearReuse 4)
-- Five shares: `2 * t < 5` is true for the order 2.
#guard secureTwo (linearReuse 5)

end MaskingTest
