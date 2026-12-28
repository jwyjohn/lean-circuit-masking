/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Reproducible wall clock measurements

Run this file with `lake env lean --run`. Each timing measures a decision on a circuit.
The order is a run time argument to the timed function.
Single large decisions have a ten minute limit. A final argument in milliseconds
can shorten the limit. A timeout prints the elapsed decision time and exits with code 124.
-/

namespace MaskingTest.FastCheck

open Masking

private def timeDecision (check : Nat → Bool) (t : Nat)
    (started : Option (IO.Promise Nat)) : BaseIO (Bool × Nat) := do
  let start ← IO.monoNanosNow
  if let some clock := started then clock.resolve start
  let result := check t
  let stop ← IO.monoNanosNow
  return (result, stop - start)

private def cutoff (label : String) (elapsed : Nat) : IO (Bool × Nat) := do
  IO.println s!"{label} cutoff {elapsed / 1000} us"
  (← IO.getStdout).flush
  IO.Process.exit 124

private def limitedDecision (label : String) (check : Nat → Bool) (t ms : Nat) :
    IO (Bool × Nat) := do
  let limit := ms * 1000000
  let clock ← IO.Promise.new
  let worker ← BaseIO.asTask (timeDecision check t (some clock)) .dedicated
  let start ← IO.wait clock.result!
  while !(← IO.hasFinished worker) do
    let elapsed := (← IO.monoNanosNow) - start
    if elapsed ≥ limit then
      if ← IO.hasFinished worker then break
      return ← cutoff label elapsed
    IO.sleep (min 50 ((limit - elapsed + 999999) / 1000000)).toUInt32
  let (answer, duration) := worker.get
  if duration > limit then return ← cutoff label duration
  return (answer, duration)

/-- Time a decision and check its expected answer. The optional limit is in milliseconds. -/
def measure (name : String) (n k t : Nat) (expected : Bool) (check : Nat → Bool)
    (limitMs : Option Nat := none) : IO Unit := do
  let label := s!"{name} n={n} k={k} t={t}"
  let (result, elapsed) ← match limitMs with
    | none => timeDecision check t none
    | some ms => limitedDecision label check t ms
  unless result == expected do throw (IO.userError s!"unexpected result for {name} {n} {k} {t}")
  IO.println s!"{label} result={result} {elapsed / 1000} us"
  (← IO.getStdout).flush

/-- Measure the parameter grid for the standard security orders. -/
def grid : IO Unit := do
  for k in [1, 2, 3] do
    for n in [2, 3, 4] do
      measure "refreshMasks NI" n k (n - 1) true (fastIsNI (refreshMasks n k))
      measure "fullRefresh SNI" n k (n - 1) true (fastIsSNI (fullRefresh n k))
    for n in [2, 3] do
      measure "iswMul SNI" n k (n - 1) true (fastIsSNI (iswMul n k))
    measure "goubinB2A probing" 2 k 1 true
      (fastIsProbingSecure (goubinB2A k) (xorEncoding 2 k))
    measure "goubinA2B probing" 2 k 1 true
      (fastIsProbingSecure (goubinA2B k) (addEncoding 2 (BitVec k)))
    measure "bczB2A SNI" 2 k 1 true (fastIsSNI (bczB2A 2 k))
  measure "bczB2A SNI" 3 1 2 true (fastIsSNI (bczB2A 3 1))

/-- Compare both engines on the same circuit, parameters and expected answer. -/
def compareChecks (name : String) (n k t : Nat) (expected : Bool)
    (fast generic : Nat → Bool) : IO Unit := do
  measure ("fast " ++ name) n k t expected fast
  measure ("generic " ++ name) n k t expected generic

/-- Cases in the ordinary security test file. -/
def ordinary : IO Unit := do
  for t in [1, 2] do
    compareChecks "domAnd SNI" 2 1 t (t == 1) (fastIsSNI domAnd)
      (fun j => decide (IsSNI (domAnd.toGadget boolInterp) j))
  compareChecks "domAnd probing" 2 1 1 true (fastIsProbingSecure domAnd (boolEncoding 2))
    (fun j => decide (IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) j))
  compareChecks "domAnd PINI" 2 1 1 false (fastIsPINI domAnd)
    (fun j => decide (IsPINI (domAnd.toGadget boolInterp) j))
  compareChecks "goubinB2A probing" 2 2 1 true
    (fastIsProbingSecure (goubinB2A 2) (xorEncoding 2 2))
    (fun j => decide (IsProbingSecure (gadget 2 (goubinB2A 2)) (xorEncoding 2 2) j))
  for k in [1, 2] do
    compareChecks "goubinB2A NI" 2 k 1 (k == 1) (fastIsNI (goubinB2A k))
      (fun j => decide (IsNI (gadget k (goubinB2A k)) j))
  compareChecks "goubinA2B probing" 2 2 1 true
    (fastIsProbingSecure (goubinA2B 2) (addEncoding 2 (BitVec 2)))
    (fun j => decide (IsProbingSecure (gadget 2 (goubinA2B 2)) (addEncoding 2 (BitVec 2)) j))
  compareChecks "goubinSNI SNI" 2 2 1 true (fastIsSNI (goubinSNI 2))
    (fun j => decide (IsSNI (gadget 2 (goubinSNI 2)) j))
  compareChecks "xorGadget NI" 2 1 2 true (fastIsNI (xorGadget 2 1))
    (fun j => decide (IsNI (gadget 1 (xorGadget 2 1)) j))
  compareChecks "xorGadget PINI" 2 1 2 true (fastIsPINI (xorGadget 2 1))
    (fun j => decide (IsPINI (gadget 1 (xorGadget 2 1)) j))
  compareChecks "xorGadget SNI" 2 1 1 false (fastIsSNI (xorGadget 2 1))
    (fun j => decide (IsSNI (gadget 1 (xorGadget 2 1)) j))
  for t in [1, 2] do
    compareChecks "bczB2A SNI" 2 2 t (t == 1) (fastIsSNI (bczB2A 2 2))
      (fun j => decide (IsSNI (gadget 2 (bczB2A 2 2)) j))

/-- Cases from the slow file for the refresh with a single accumulating share. -/
def refreshComparisons : IO Unit := do
  for (n, k) in [(2, 2), (3, 1)] do
    compareChecks "refreshMasks NI" n k n true (fastIsNI (refreshMasks n k))
      (fun j => decide (IsNI (gadget k (refreshMasks n k)) j))
    compareChecks "refreshMasks PINI" n k n true (fastIsPINI (refreshMasks n k))
      (fun j => decide (IsPINI (gadget k (refreshMasks n k)) j))
    compareChecks "refreshMasks SNI" n k 1 true (fastIsSNI (refreshMasks n k))
      (fun j => decide (IsSNI (gadget k (refreshMasks n k)) j))
  compareChecks "refreshMasks SNI" 3 1 2 false (fastIsSNI (refreshMasks 3 1))
    (fun j => decide (IsSNI (gadget 1 (refreshMasks 3 1)) j))

/-- The full refresh and multiplication cases from the slow file. -/
def otherComparisons : IO Unit := do
  for (n, k) in [(2, 2), (3, 1)] do
    compareChecks "fullRefresh SNI" n k (n - 1) true (fastIsSNI (fullRefresh n k))
      (fun j => decide (IsSNI (gadget k (fullRefresh n k)) j))
  compareChecks "iswMul PINI" 2 1 1 false (fastIsPINI (iswMul 2 1))
    (fun j => decide (IsPINI (gadget 1 (iswMul 2 1)) j))
  for k in [1, 2] do
    compareChecks "iswMul SNI" 2 k 1 true (fastIsSNI (iswMul 2 k))
      (fun j => decide (IsSNI (gadget k (iswMul 2 k)) j))

end MaskingTest.FastCheck

open Masking MaskingTest.FastCheck

private def timeLimit : List String → IO Nat
  | [] => pure 600000
  | [arg] => do
    let some ms := arg.toNat? | throw (IO.userError "expected a limit in milliseconds")
    unless 0 < ms && ms ≤ 600000 do throw (IO.userError "limit must be 1 to 600000 ms")
    return ms
  | _ => throw (IO.userError "expected at most one limit")

/-- Each command runs one group or one large decision. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["grid"] => grid
  | ["ordinary"] => ordinary
  | ["refresh"] => refreshComparisons
  | ["other"] => otherComparisons
  | "isw" :: width :: rest =>
    let some k := width.toNat? | throw (IO.userError "expected an ISW word width")
    measure "iswMul SNI" 4 k 3 true (fastIsSNI (iswMul 4 k)) (some (← timeLimit rest))
  | "bcz" :: rest =>
    measure "bczB2A SNI" 3 2 2 true (fastIsSNI (bczB2A 3 2)) (some (← timeLimit rest))
  | "bcz4" :: rest =>
    measure "bczB2A SNI" 4 1 3 true (fastIsSNI (bczB2A 4 1)) (some (← timeLimit rest))
  | "bcz-batch" :: shares :: width :: rest =>
    let some n := shares.toNat? | throw (IO.userError "expected a share count")
    let some k := width.toNat? | throw (IO.userError "expected a BCZ word width")
    measure "batched bczB2A SNI" n k (n - 1) true
      (fun t => FastCheck.batchedSNI (bczB2A n k) (wordInterp k) BitVec.equivFin.toEquiv
        t 1024 64) (some (← timeLimit rest))
  | _ => throw (IO.userError
      "expected grid, ordinary, refresh, other, isw WIDTH, bcz, bcz4 or bcz-batch SHARES WIDTH")
