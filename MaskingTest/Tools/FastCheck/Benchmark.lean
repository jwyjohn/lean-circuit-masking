/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Reproducible wall clock measurements

Run this file with `lake env lean --run`. Each timing measures a decision on a circuit.
The order is a run time argument to the timed function.
-/

namespace MaskingTest.FastCheck

open Masking

/-- Time a decision and check its expected answer. -/
def measure (name : String) (n k t : Nat) (expected : Bool) (check : Nat → Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := check t
  let stop ← IO.monoNanosNow
  unless result == expected do throw (IO.userError s!"unexpected result for {name} {n} {k} {t}")
  IO.println s!"{name} n={n} k={k} t={t} result={result} {(stop - start) / 1000} us"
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

/-- Each command runs one group or one large decision. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["grid"] => grid
  | ["ordinary"] => ordinary
  | ["refresh"] => refreshComparisons
  | ["other"] => otherComparisons
  | ["isw", width] =>
    let k := width.toNat!
    measure "iswMul SNI" 4 k 3 true (fastIsSNI (iswMul 4 k))
  | ["bcz"] => measure "bczB2A SNI" 3 2 2 true (fastIsSNI (bczB2A 3 2))
  | ["bcz4"] => measure "bczB2A SNI" 4 1 3 true (fastIsSNI (bczB2A 4 1))
  | _ => throw (IO.userError "expected grid, ordinary, refresh, other, isw WIDTH, bcz or bcz4")
