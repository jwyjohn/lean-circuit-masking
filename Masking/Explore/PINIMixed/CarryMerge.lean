/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarrySave

/-!
# Merge two carry-save pairs on adjacent intervals

Separate each of the two concatenated rows into its left and right
parts. Compress three of the resulting words while the fourth waits.
Compress the remaining three words together.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.CSA
open Prefix
variable {n k l r m : ℕ}

/-- Select a row, then pad each half with local zeros. -/
def halves (l r k : ℕ) (i : Fin 2) : Box (l+r) k 2 2
    (fun x => Merge.halves l r (fun _ => x i)) (l+r) 0 0 0 := by
  let A := Box.delay (l+r) k i 0
  let B := Merge.expand (l+r) k l
  refine ⟨A.stage.seq B,fun x _ j => Merge.decode (fun _ => x i) j,?_,?_,?_,?_⟩
  · exact (congrArg (· + (l+r)) A.gates).trans (by simp)
  · exact (congrArg (· + 0) A.regs).trans (by simp)
  · exact congrArg (· + 0) A.words
  · exact congrArg (· + 0) A.depth

/-- Four words in the order left row zero, right row zero, left row one, right row one. -/
def parts (l r : ℕ) (x : Data (l+r) k (Fin 2)) : Fin 4 → BitVec k :=
  let u := Merge.halves l r (fun _ => x 0)
  let v := Merge.halves l r (fun _ => x 1)
  ![u 0,u 1,v 0,v 1]

/-- Split both rows in parallel, with one zero per index and row. -/
def spread (l r k : ℕ) : Box (l+r) k 2 4 (parts l r) ((l+r)+(l+r)) 0 0 0 := by
  let A := halves l r k 0
  let B := halves l r k 1
  let sel : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inl 0,.inl 1,.inr 0,.inr 1]
  refine ⟨A.stage.fork B.stage sel (A.depth.trans B.depth.symm),?_,
    congrArg₂ (· + ·) A.gates B.gates,congrArg₂ (· + ·) A.regs B.regs,
    congrArg₂ (· + ·) A.words B.words,A.depth⟩
  intro x u i
  let z := splitTape A.stage.r B.stage.r u
  fin_cases i
  · exact A.correct x z.1 0
  · exact A.correct x z.1 1
  · exact B.correct x z.2 0
  · exact B.correct x z.2 1

/-- Two consecutive compressors turn four words into two. -/
def reduceFour (x : Fin 4 → BitVec k) : Fin 2 → BitVec k :=
  let y := reduce ![x 0,x 1,x 2]
  reduce ![y 0,y 1,x 3]

/-- The output sum equals the sum of the two child sums. -/
theorem four_sum (x : Fin 4 → BitVec k) :
    reduceFour x 0 + reduceFour x 1 = (x 0 + x 2) + (x 1 + x 3) := by
  unfold reduceFour
  rw [reduce_sum]
  change reduce ![x 0,x 1,x 2] 0 + reduce ![x 0,x 1,x 2] 1 + x 3 = _
  rw [reduce_sum]
  change x 0 + x 1 + x 2 + x 3 = _
  ac_rfl

/-- A four-word merge uses only the union of the child indices. -/
def merge (l r k : ℕ) : Box (l+r) k 2 2 (fun x => reduceFour (parts l r x))
    (2*gates (l+r)+24*(l+r)) (2*regs (l+r)+10*(l+r)) (2*Product.pairs (l+r)) 4 := by
  let A := triple (Box.select (l+r) k (0 : Fin 4) 1) (Box.delay (l+r) k (2 : Fin 4) 0)
  let B := triple (A.seq (compress (l+r) k)) (Box.delay (l+r) k (3 : Fin 4) 2)
  exact ((spread l r k).seq (B.seq (compress (l+r) k))).change
    (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl

/-- The merge supports every request inside a larger interval. -/
theorem merge_refl (l r k : ℕ) : (merge l r k).stage.Reflexive := by
  unfold merge Box.change
  dsimp only
  repeat' first
    | exact compress_refl _ _
    | apply Stage.fork_refl
    | apply Stage.seq_refl
    | exact fun _ _ _ => trivial
    | rfl

/-- Register depth before the one final prefix addition. -/
def levels (n : ℕ) := 2*(Nat.clog 2 n - 1) + 2*Nat.clog 2 ((n+2)/3)

/-- A larger interval takes at least as many stages. -/
theorem levels_mono : Monotone levels := by
  intro a b h
  have := Nat.clog_mono_right 2 h
  have := Nat.clog_mono_right 2 (show (a+2)/3 ≤ (b+2)/3 by omega)
  unfold levels
  omega

/-- Above three inputs the longer child determines the merge time. -/
theorem levels_split (hn : 4 ≤ n) : levels n = levels (n-n/2) + 4 := by
  have h := Nat.clog_of_two_le (b := 2) (by decide) (show 2 ≤ (n+2)/3 by omega)
  rw [show ((n+2)/3+2-1)/2 = (n-n/2+2)/3 by omega] at h
  have e := Nat.clog_of_two_le (b := 2) (by decide) (show 2 ≤ n by omega)
  rw [show (n+2-1)/2 = n-n/2 by omega] at e
  have := Nat.clog_pos (b := 2) (by decide) (show 1 < n-n/2 by omega)
  unfold levels
  omega

end Masking.PINIMixed.Pipeline.CSA
