/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.WordSaving
public import Masking.Explore.PINILimits.Parity

/-!
# The low bit of each output of the interval tree

Each merge delays the original shares and adds a shifted carry by XOR.
This preserves the low bit at each position, including at odd splits.
-/

@[expose] public section

namespace Masking.PINIConv

open PINILimits PINIMixed PINIMixed.Pipeline

namespace PairParity

variable {n k l r h : ℕ}

private theorem shifted (x y : BitVec k) : par (x ^^^ (y <<< 1)) = par x := by
  simp [par,BitVec.getLsbD_shiftLeft]

private theorem merge (hn : 2 ≤ l+r) (x : Data (l+r) k (Fin 1))
    (u : Tape k (Merge.add k l r hn).stage.r) (j : Fin (l+r)) :
    par ((Merge.add k l r hn).stage.run x u 0 j) = par (x 0 j) := by
  apply shifted

/-- The low bit of a share is independent of the tape. -/
def Keeps (A : Interval.Plan n k (0 : Fin 1) h) : Prop :=
  ∀ x u j, par (A.box.stage.run x u 0 j) = par (x 0 j)

private theorem join (hl : Interval.Fits l h) (hr : Interval.Fits r h) (hn : 2 ≤ l+r)
    (he : l = (l+r)/2) (L : Interval.Plan l k (0 : Fin 1) h)
    (R : Interval.Plan r k (0 : Fin 1) h) (a : Keeps L) (b : Keeps R) :
    Keeps (Interval.join hl hr hn he L R (Merge.add k l r hn) (Merge.add_refl hn)) := by
  let A := L.box.stage.adjacent R.box.stage L.refl R.refl (L.box.depth.trans R.box.depth.symm)
  intro x u j
  let z := splitTape A.r (Merge.add k l r hn).stage.r u
  refine (merge hn (A.run x z.1) z.2 j).trans ?_
  cases j using Fin.addCases with
  | left j =>
    simp only [A,Stage.adjacent,Stage.adjacentModel,Fin.append_left]
    exact a _ _ _
  | right j =>
    simp only [A,Stage.adjacent,Stage.adjacentModel,Fin.append_right]
    exact b _ _ _

private theorem transport (e : l = n) {A : Interval.Plan l k (0 : Fin 1) h} (a : Keeps A) :
    Keeps (n := n) (e ▸ A) := by subst n; exact a

private theorem tree (h n : ℕ) (e : Interval.Fits n h) :
    Keeps (Interval.build k (0 : Fin 1) h n e) := by
  induction h generalizing n with
  | zero =>
    have : n = 1 := by unfold Interval.Fits at e; norm_num at e; omega
    subst n
    exact fun _ _ _ => rfl
  | succ h ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨hl,hr⟩ := Interval.split hn e
      have eq : n/2 + (n-n/2) = n := by omega
      have h2 : 2 ≤ n/2 + (n-n/2) := by omega
      have hj := join hl hr h2 (by omega) _ _ (ih _ hl) (ih _ hr)
      unfold Interval.build
      simp only [dite_eq_left hn]
      exact transport eq hj
    have hp : 0 < 2^(h+1) := Nat.two_pow_pos _
    have : n = 1 := by unfold Interval.Fits at e; omega
    subst n
    exact fun _ _ _ => rfl

/-- The complete interval plan preserves every low bit. -/
theorem convert (n k : ℕ) : Keeps (Interval.convert n k (0 : Fin 1)) := by
  unfold Interval.convert
  split
  · subst n
    exact fun _ _ j => j.elim0
  exact tree _ _ _

end PairParity

/-- Erasing registers preserves the entire output sharing. -/
theorem eraseRegisters_output {n k : ℕ} (c : RegisteredConversion n k)
    (x : Data n k (Fin 1)) (r : Tape k c.randCount) :
    ((eraseRegisters c).toGadget (wordInterp k)).output x r =
      (c.toGadget (regInterp (wordInterp k))).output x r := by
  funext i j
  have h : (eraseRegisters c).inputVec x r = c.inputVec x r := by
    funext a
    unfold MaskedCircuit.inputVec
    simp only [eraseRegisters]
    cases c.src a <;> rfl
  change ((eraseRegisters c).toGadget (wordInterp k)).wire
    ((c.out i j).map (Erase.lower c.program).wire) x r =
      (c.toGadget (regInterp (wordInterp k))).wire (c.out i j) x r
  cases c.out i j with
  | none => rfl
  | some w =>
    simp only [MaskedCircuit.toGadget,MaskedCircuit.wireValue,h]
    exact Erase.trace c.program _ _ w

/-- The interval tree preserves the low bit at every position on every tape. -/
theorem pairRecA2B_par (n k : ℕ) (x : Data n k (Fin 1)) (r : Tape k (pairRecA2B n k).randCount)
    (j : Fin n) :
    par (((pairRecA2B n k).toGadget (wordInterp k)).output x r 0 j) = par (x 0 j) := by
  refine (congrArg (fun y => par (y 0 j)) (eraseRegisters_output (robustRecA2B n k) x r)).trans ?_
  let A := (Interval.convert n k (0 : Fin 1)).box.stage
  exact (congrArg (fun y => par (y j)) (A.output x r 0)).trans (PairParity.convert n k x r j)

/-- Exact strong orders for the unrefreshed interval tree. -/
theorem pairRecA2B_isSNI_iff (n k t : ℕ) :
    IsSNI ((pairRecA2B n k).toGadget (wordInterp k)) t ↔ n = 0 ∨ k = 0 ∨ t = 0 := by
  constructor
  · intro h
    by_contra! ne
    let i : Fin n := ⟨0,by omega⟩
    have sim := h.simulatable_outputs {((0 : Fin 1),i)} (by simp; omega)
    let x (v : BitVec k) : Data n k (Fin 1) := fun _ _ => v
    obtain ⟨e,he⟩ := (sim (x 0) (x 1) (by intro _ _ hi; simp at hi)).exists_equiv
    have w := congrFun (he 0)
      ⟨_,Finset.mem_image_of_mem _ (Finset.mem_singleton_self ((0 : Fin 1),i))⟩
    have b := (pairRecA2B_par n k (x 1) (e 0) i).symm.trans
      ((congrArg par w).trans (pairRecA2B_par n k (x 0) 0 i))
    simp [x,par] at b
    omega
  rintro (rfl | rfl | rfl)
  · intro P O _
    refine ⟨fun _ => ∅,fun _ => Nat.zero_le _,simulatable_of_pointwise ?_⟩
    intro x y _ _
    rw [show x = y from funext fun _ => funext fun i => i.elim0]
  · intro P O _
    refine ⟨fun _ => ∅,fun _ => Nat.zero_le _,simulatable_of_pointwise ?_⟩
    intro _ _ _ _
    funext _
    exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim
  exact isSNI_zero _

end Masking.PINIConv
