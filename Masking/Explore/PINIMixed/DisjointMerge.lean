/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OffDiagonal
public import Masking.Security.Folklore.XorSum

/-!
# Prefix addition on two disjoint blocks

The concatenated vector is already the propagate sharing. Supply one
local zero per index to the off-diagonal product for the generate sharing.
Both paths meet at depth two and then use the ordinary prefix circuit.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Merge

open Prefix
variable {n k l r : ℕ}

/-- Split a Boolean word at an arbitrary boundary. -/
theorem xor_split (v : Fin (l+r) → BitVec k) :
    xorSum v = xorSum (fun i => v (Fin.castAdd r i)) ^^^
      xorSum (fun j => v (Fin.natAdd l j)) := by
  rw [xorSum_eq_sum,xorSum_eq_sum,xorSum_eq_sum]
  exact Fin.sum_univ_add (M := XorWord k) v

/-- Boolean values of the two input intervals. -/
def halves (l r : ℕ) (x : Data (l+r) k (Fin 1)) : Fin 2 → BitVec k :=
  ![xorSum (fun i => x 0 (Fin.castAdd r i)),xorSum (fun j => x 0 (Fin.natAdd l j))]

/-- Each index supplies data to exactly one operand. -/
def pad (l : ℕ) (x : Data n k (Fin 1)) : Data n k (Fin 2) :=
  fun i j => if (i = 0 ↔ j.val < l) then x 0 j else 0

/-- Each local product is zero. -/
theorem disjoint (l : ℕ) (x : Data n k (Fin 1)) (i : Fin n) :
    pad l x 0 i &&& pad l x 1 i = 0 := by
  by_cases h : i.val < l <;> simp [pad,h]

/-- Padding preserves the two interval values. -/
theorem decode (x : Data (l+r) k (Fin 1)) (i : Fin 2) :
    xorSum (pad l x i) = halves l r x i := by
  rw [xor_split]
  have h (m : ℕ) : xorSum (fun _ : Fin m => 0#k) = 0#k := xorSum_const_zero
  fin_cases i <;> simp [pad,halves,h]

/-- Wire each operand with the other interval set to zero. -/
def expand (n k l : ℕ) : Stage n k (Fin 1) (Fin 2) where
  toModel := {
    r := 0, g := n, q := 0, d := 0
    run := fun x _ => pad l x
    Lab := Fin n, need := id, out := id, index := fun _ => rfl
    view := fun _ _ _ _ _ => True
    raw := fun i => i.elim0 }
  sim := fun P _ _ => ⟨P,le_rfl,fun _ h => Finset.mem_union_right _ h,
    fun _ _ _ => ⟨Equiv.refl _,fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩⟩
  build := by
    intro C p d x _ s _ ins _ safe
    let t := tabulate (f := fun _ _ => 0) (s := s) p 1 0 d fun _ keep j => by
      let v := keep (ins 0 j)
      have hs : Safe C (s j) := (safe j).weaken fun _ _ h => h.1
      let b := binary .xor hs v v
      exact b.give (b.result.cast (fun _ => BitVec.xor_self) (max_self _))
    refine (t.cost (a := n) (b := 0) (Nat.mul_one _) (Nat.mul_zero _)).give (fun i j => ?_)
    by_cases h : i = 0 ↔ j.val < l
    · exact ((t.keep (ins 0 j)).cast (fun _ => (ite_eq_left h).symm) rfl).use fun _ _ e => e.1
    exact ((t.result j).cast (fun _ => (ite_eq_right h).symm) rfl).use fun _ _ e => e.1

/-- Initial generate sharing from the two padded operands. -/
def generate (k l r : ℕ) (hn : 2 ≤ l+r) :
    Box (l+r) k 1 1 (fun x _ => halves l r x 0 &&& halves l r x 1)
      ((l+r)+(l+r)*(1+9*(l+r-1))) ((l+r)*(1+4*(l+r-1))) (Product.pairs (l+r)) 2 := by
  let A := expand (l+r) k l
  let B := Product.offStage (l+r) k hn
  obtain ⟨hg,hq,hw,hd⟩ := Product.off_cost (k := k) hn
  refine ⟨A.seq B,?_,congrArg ((l+r) + ·) hg,(Nat.zero_add _).trans hq,
    (Nat.zero_add _).trans hw,(Nat.zero_add _).trans hd⟩
  intro x a i
  rw [Subsingleton.elim i 0]
  let z := splitTape A.r B.r a
  exact (Product.off_correct hn (pad l x) z.2 (disjoint l x)).trans
    (congrArg₂ (· &&& ·) (decode x 0) (decode x 1))

/-- Cost per merge in gates, including the local zeros and all registers. -/
def gates (k n : ℕ) := ksRounds k * (18*n^2-n)

/-- Cost per merge in registers. -/
def regs (k n : ℕ) := ksRounds k * (8*n^2+2*n)

/-- Cost per merge in random words. -/
def words (k n : ℕ) := addWords n k

/-- Exact savings against the full adder, including the padding cost here. -/
theorem savings (n k : ℕ) :
    gates k n + 4*n = addGates n k ∧ regs k n + 2*n = addRegs n k := by
  have h : n * (n-1) + n = n^2 := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; ring
  have e : 18*n^2-n+n = 18*n^2 := by omega
  have a : Prefix.gates n + 4*n = 9*n^2 := by unfold Prefix.gates; nlinarith
  have b : Prefix.regs n + n = 4*n^2 := by unfold Prefix.regs; nlinarith
  unfold gates regs addGates addRegs
  constructor <;> nlinarith [congrArg (ksRounds k * ·) a,congrArg (ksRounds k * ·) b,
    congrArg (ksRounds k * ·) e]

/-- Merge adjacent Boolean sharings by modular addition. -/
def add (k l r : ℕ) (hn : 2 ≤ l+r) :
    Box (l+r) k 1 1 (fun x _ => halves l r x 0 + halves l r x 1)
      (gates k (l+r)) (regs k (l+r)) (words k (l+r)) (addDepth k) := by
  let m := ksRounds k - 1
  have hm : ksRounds k = m+1 := by have := one_le_ksRounds k; omega
  let init := (Box.delay (l+r) k (0 : Fin 1) 2).pair (generate k l r hn)
  refine (init.seq (finish (l+r) k m)).change ?_ ?_ ?_ ?_ ?_
  · intro x i
    let a := halves l r x 0
    let b := halves l r x 1
    change xorSum (x 0) ^^^ (state k ![xorSum (x 0),a &&& b] (m+1) 1 <<< 1) = a+b
    rw [show xorSum (x 0) = ksP a b 0 from xor_split _,
      show a &&& b = ksG a b 0 from rfl,state_eq,← hm]
    exact (add_eq_xor_ksG _ _ _ (le_two_pow_ksRounds k)).symm
  · apply Nat.add_right_cancel (m := 4*(l+r))
    rw [(savings (l+r) k).1,addGates,hm,Prefix.gates]
    ring
  · apply Nat.add_right_cancel (m := 2*(l+r))
    rw [(savings (l+r) k).2,addRegs,hm,Prefix.regs]
    ring
  · rw [words,addWords,hm]; ring
  · rw [addDepth,hm]; ring

private theorem pair_refl {a b c d e f g m : ℕ} {v w : Data n k (Fin m) → Fin 1 → BitVec k}
    {A : Box n k m 1 v a b c d} {B : Box n k m 1 w e f g d}
    (ha : A.stage.Reflexive) (hb : B.stage.Reflexive) : (A.pair B).stage.Reflexive :=
  Stage.fork_refl (eq := A.depth.trans B.depth.symm) ha hb

private theorem shifted_refl (i : Fin 2) (m : ℕ) :
    (shifted n k i m).stage.Reflexive :=
  Stage.seq_refl (pair_refl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (Product.model_refl _ _)

private theorem generate_refl (m : ℕ) : (Prefix.generate n k m).stage.Reflexive :=
  Stage.seq_refl (pair_refl (fun _ _ _ => trivial) (shifted_refl 1 m))
    (fun _ _ _ => trivial)

private theorem loop_refl (m : ℕ) : (loop n k m).stage.Reflexive := by
  induction m with
  | zero => exact fun _ _ _ => trivial
  | succ m ih =>
    exact Stage.seq_refl ih (pair_refl (shifted_refl 0 m) (generate_refl m))

private theorem finish_refl (m : ℕ) : (finish n k m).stage.Reflexive :=
  Stage.seq_refl (pair_refl (fun _ _ _ => trivial)
    (Stage.seq_refl (Stage.seq_refl (loop_refl m) (generate_refl m)) (fun _ _ _ => trivial)))
    (fun _ _ _ => trivial)

/-- The merge also supports requests that saturate its input interval. -/
theorem add_refl (hn : 2 ≤ l+r) : (add k l r hn).stage.Reflexive :=
  Stage.seq_refl (pair_refl (fun _ _ _ => trivial)
    (Stage.seq_refl (fun _ _ _ => trivial) (Product.off_refl hn))) (finish_refl _)

end Masking.PINIMixed.Pipeline.Merge
