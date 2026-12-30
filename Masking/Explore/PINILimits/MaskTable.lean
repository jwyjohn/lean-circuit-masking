/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Lanes

/-!
# A finite test for continuations of two XOR masks

The search admits each gate whose low bits can still give zero on a changed
input. The last two gates either work in parallel or one uses the other.
In the latter case invert the last gate to obtain a list of required values.
The bit set in the disjointness test only speeds up negative membership tests.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

/-- The packed first input. -/
def a := code fun s => s.1

/-- The packed second input. -/
def b := code fun s => s.2.1

/-- The packed tape. -/
def r := code fun s => s.2.2

/-- Both masked shares are available along with the raw ports. -/
def start := [a, b, r, a ^^^ r, b ^^^ r]

/-- All binary operations of the restricted basis, in both orders. -/
def gate (x y : ℕ) := [x ^^^ y, add x y, sub x y, sub y x]

/-- A list of possible values of the next gate. -/
def step (l : List ℕ) :=
  (l.flatMap fun x => l.flatMap fun y => [x ^^^ y, add x y, sub x y]).filter possible

/-- A bit for the residue of a code. -/
def mark (x : ℕ) : ℕ := 1 <<< (x % 8191)

/-- A set of residues represented by bits. -/
def bitmap : List ℕ → ℕ
  | [] => 0
  | x :: xs => mark x ||| bitmap xs

/-- Compare full codes when residues coincide. -/
def apart (w v : List ℕ) :=
  let m := bitmap v
  w.all fun x => (mark x &&& m == 0) || !(v.contains x)

/-- The required other output for each candidate output. True selects A2B. -/
def target (d : Bool) (z : ℕ) := if d then add a b ^^^ z else sub (a ^^^ b) z

/-- Exclude a pair of output values and each inverse of a final binary gate. -/
def check (d : Bool) (p : List ℕ) :=
  let w := p ++ step p
  let ts := (p.map (target d)).filter possible
  let inv := ts.flatMap fun t => p.flatMap (gate t)
  apart w (inv ++ w.map (target d))

/-- Test every continuation of the given length before the final two gates. -/
def checkMore (d : Bool) : ℕ → List ℕ → Bool
  | 0, p => check d p
  | n+1, p => (step p).eraseDups.all fun x => checkMore d n (x :: p)

private theorem mem_bitmap {x : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    (bitmap xs).testBit (x % 8191) = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [bitmap, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h
    · simp [mark, Nat.shiftLeft_eq]
    · simp [ih h]

/-- A successful disjointness test excludes every common value. -/
theorem apart_sound {w v : List ℕ} (h : apart w v = true) {x : ℕ}
    (hw : x ∈ w) (hv : x ∈ v) : False := by
  have he := List.all_eq_true.mp h x hw
  simp only [List.contains_iff_mem.mpr hv, Bool.not_true, Bool.or_false, beq_iff_eq] at he
  have hh := congrArg (fun n : ℕ => n.testBit (x % 8191)) he
  simp [mem_bitmap hv, mark, Nat.shiftLeft_eq] at hh

end Masking.PINILimits.Lanes
