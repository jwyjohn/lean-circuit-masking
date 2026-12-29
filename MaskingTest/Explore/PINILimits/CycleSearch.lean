import Masking.Explore.PINILimits.Cycle

/-!
# Assigning the three masks at width two

Search all 27 assignments of the two random bits and their parity to the
three corrections. Check the decoder equations and then the order-two budget.
-/

namespace MaskingTest.PINILimits

open Masking Masking.PINILimits

private def variant (p : Fin 3 → Fin 3) :
    BuildM (wordSignature 2) 4 (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let s ← Word.shl r 1
  let t ← Word.and r (← Word.const 2)
  let u ← Word.xor s t
  let m := ![s,t,u]
  let a ← Word.shl 0 1
  let b ← Word.shl 1 1
  let c ← Word.shl 2 1
  let x ← cycleAdjust 0 b a (m (p 0))
  let y ← cycleAdjust 1 c b (m (p 1))
  let z ← cycleAdjust 2 a c (m (p 2))
  pure [[x,y,z]]

private def correct (p : Fin 3 → Fin 3) : Bool :=
  let c := MaskedCircuit.build 1 3 3 1 1 (variant p)
  let G := c.toGadget (wordInterp 2)
  MaskedCircuit.buildOk 1 3 3 1 1 (variant p) &&
    decide (Implements G (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) fun s => s) &&
    decide (Implements G (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) fun s => s)

private def hits := (Finset.univ : Finset (Fin 3 → Fin 3)).filter (fun p => correct p)

#guard hits.card == 6
#guard decide (∀ p ∈ hits, Function.Injective p)
#guard decide (∀ p ∈ hits, fastIsPINI (MaskedCircuit.build 1 3 3 1 1 (variant p)) 2 = true)
#guard fastIsPINI cycleTwo 2

end MaskingTest.PINILimits
