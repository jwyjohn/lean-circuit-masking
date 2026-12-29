/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredB2A

/-!
# The registered one-word conversion at small widths

Four sets cover all extended probes. The last set consists of two registers.
At fixed inputs the register at gate 8 is uniform. For widths at most two,
this register and the first input share determine the register at gate 5.
-/

@[expose] public section

namespace Masking.PINIMixed

open Cslib.Circuits Registered

variable {k : ℕ}

private abbrev W := Option (Wire 3 10)

private abbrev G (k : ℕ) : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → BitVec k) W :=
  (goubinB2AReg k).toGadget (regInterp (wordInterp k))

private def first (x γ : BitVec k) := (x - γ) ^^^ (x ^^^ γ)

private def second (x y γ : BitVec k) := ((x ^^^ γ) ^^^ y) - y

private def gates (x y γ : BitVec k) : Fin 10 → BitVec k :=
  ![x ^^^ γ, x ^^^ γ, y ^^^ γ, x - γ, first x γ, first x γ,
    x ^^^ γ ^^^ y, second x y γ, second x y γ, second x y γ ^^^ first x γ]

private theorem determines (hk : k ≤ 2) :
    ∀ x y γ : BitVec k, first x γ = first x (x ^^^ second x y γ) := by
  have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases he with rfl | rfl | rfl <;> decide

private def emitAt {g : ℕ} (p : Prog k 1 g) (op : RegOp (WordOp k)) (ids : List ℕ)
    (h : ∀ i : Fin ((regSignature (wordSignature k)).Arity op),
      (resolve 3 g (ids.getD i.val 0)).isSome) : Prog k 1 (g+1) :=
  p.gate ⟨op, fun i => (resolve 3 g (ids.getD i.val 0)).get (h i)⟩

private def net (k : ℕ) : Prog k 1 10 :=
  let p := emitAt (k := k) .empty (.gate .xor) [0,2] (of_decide_eq_true rfl)
  let p := emitAt p .reg [3] (of_decide_eq_true rfl)
  let p := emitAt p (.gate .xor) [1,2] (of_decide_eq_true rfl)
  let p := emitAt p (.gate .sub) [0,2] (of_decide_eq_true rfl)
  let p := emitAt p (.gate .xor) [6,3] (of_decide_eq_true rfl)
  let p := emitAt p .reg [7] (of_decide_eq_true rfl)
  let p := emitAt p (.gate .xor) [4,1] (of_decide_eq_true rfl)
  let p := emitAt p (.gate .sub) [9,1] (of_decide_eq_true rfl)
  let p := emitAt p .reg [10] (of_decide_eq_true rfl)
  emitAt p (.gate .xor) [11,8] (of_decide_eq_true rfl)

private theorem program (k : ℕ) : (goubinB2AReg k).program = net k := rfl

private theorem evalNet (x y γ : BitVec k) :
    gates x y γ = (net k).eval (regInterp (wordInterp k)) ![x,y,γ] := by
  have h : (net k).evalVector (regInterp (wordInterp k)) ![x,y,γ] =
      #v[x ^^^ γ, x ^^^ γ, y ^^^ γ, x - γ, first x γ, first x γ,
        x ^^^ γ ^^^ y, second x y γ, second x y γ, second x y γ ^^^ first x γ] := rfl
  funext i
  rw [← Program.evalVector_getElem, h]
  fin_cases i <;> rfl

private theorem evalGate (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) (j : Fin 10) :
    (G k).wire (some (.gate j)) x ρ = gates (x 0 0) (x 0 1) (ρ 0) j := by
  have h : (goubinB2AReg k).inputVec x ρ = ![x 0 0,x 0 1,ρ 0] := by
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  rw [evalNet, ← program, ← h]
  rfl

private def left : Finset W :=
  {none, some (.input 0), some (.input 2), some (.gate 1), some (.gate 5)}

private def right : Finset W := {some (.input 1), some (.input 2)}

private def middle : Finset W := {some (.input 1), some (.gate 1), some (.gate 8)}

private def last : Finset W := {some (.gate 8), some (.gate 5)}

private def ext (k : ℕ) : W → Finset W
  | none => {none}
  | some w => (glitchWire (net k) (isRegGate (net k)) w).image some

private theorem ext_eq (k : ℕ) : (goubinB2AReg k).glitchExt = ext k := by
  funext w
  cases w <;> rfl

private abbrev inputs {g : ℕ} (p : Prog k 1 g) (j : Fin g) (a b : Wire 3 g) : Prop :=
  ∀ i, (p.lines j).wires i = if i.val = 0 then a else b

private theorem pairCone {j : Fin 10} (a b : Wire 3 10) {P : Finset W}
    (hr : isRegGate (net k) j = false)
    (args : inputs (net k) j a b)
    (ha : ext k (some a) ⊆ P) (hb : ext k (some b) ⊆ P) :
    ext k (some (.gate j)) ⊆ P := by
  rw [ext, glitchWire_gate, glitchCone_of_not_isReg _ _ _ hr, Finset.biUnion_image]
  refine Finset.biUnion_subset.mpr fun i _ => ?_
  rw [args i]
  split
  · exact ha
  · exact hb

private theorem regCone {j : Fin 10} {P : Finset W} (hr : isRegGate (net k) j = true)
    (h : some (.gate j) ∈ P) : ext k (some (.gate j)) ⊆ P := by
  rw [ext, glitchWire_gate, glitchCone_of_isReg _ _ _ hr, Finset.image_singleton]
  exact Finset.singleton_subset_iff.mpr h

private theorem liftInputs {g : ℕ} {p : Prog k 1 g}
    {l : Line (regSignature (wordSignature k)) 3 g} {j : Fin g} {a b : Fin 3}
    (h : inputs p j (.input a) (.input b)) :
    inputs (p.gate l) j.castSucc (.input a) (.input b) := by
  unfold inputs
  rw [Program.lines_gate_castSucc]
  intro i
  change ((p.lines j).wires i).castSucc = _
  rw [h i]
  split <;> rfl

private theorem aInputs (k : ℕ) : inputs (net k)
    (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    (.input 0) (.input 2) := by
  simp only [net, emitAt]
  repeat apply liftInputs
  unfold inputs
  exact of_decide_eq_true rfl

private theorem bInputs (k : ℕ) : inputs (net k)
    (2 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    (.input 1) (.input 2) := by
  simp only [net, emitAt]
  repeat apply liftInputs
  unfold inputs
  exact of_decide_eq_true rfl

private theorem aCone (k : ℕ) : ext k (some (.gate 0)) ⊆ left :=
  pairCone (k := k)
    (j := (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (.input 0) (.input 2) rfl (aInputs k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem bCone (k : ℕ) : ext k (some (.gate 2)) ⊆ right :=
  pairCone (k := k) (j := (2 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (.input 1) (.input 2) rfl (bInputs k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem uCone (k : ℕ) : ext k (some (.gate 3)) ⊆ left :=
  pairCone (.input 0) (.input 2) rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

private theorem tCone (k : ℕ) : ext k (some (.gate 4)) ⊆ left :=
  pairCone (.gate 3) (.gate 0) rfl (of_decide_eq_true rfl) (uCone k) (aCone k)

private theorem vCone (k : ℕ) : ext k (some (.gate 6)) ⊆ middle :=
  pairCone (.gate 1) (.input 1) rfl (of_decide_eq_true rfl) (regCone rfl (by decide))
    (of_decide_eq_true rfl)

private theorem wCone (k : ℕ) : ext k (some (.gate 7)) ⊆ middle :=
  pairCone (.gate 6) (.input 1) rfl (of_decide_eq_true rfl) (vCone k) (of_decide_eq_true rfl)

private theorem finalCone (k : ℕ) : ext k (some (.gate 9)) ⊆ last :=
  pairCone (.gate 8) (.gate 5) rfl (of_decide_eq_true rfl) (regCone rfl (by decide))
    (regCone rfl (by decide))

private theorem cover (k : ℕ) : ∀ w : W,
    ext k w ⊆ left ∨ ext k w ⊆ right ∨ ext k w ⊆ middle ∨ ext k w ⊆ last := by
  rintro (_ | (i | i))
  · exact .inl (of_decide_eq_true rfl)
  · fin_cases i <;> exact of_decide_eq_true rfl
  · fin_cases i
    · exact .inl (aCone k)
    · exact .inl (regCone rfl (by decide))
    · exact .inr (.inl (bCone k))
    · exact .inl (uCone k)
    · exact .inl (tCone k)
    · exact .inl (regCone rfl (by decide))
    · exact .inr (.inr (.inl (vCone k)))
    · exact .inr (.inr (.inl (wCone k)))
    · exact .inr (.inr (.inl (regCone rfl (by decide))))
    · exact .inr (.inr (.inr (finalCone k)))

private theorem simLeft (k : ℕ) : Simulatable ((G k).obs left) (fun _ => {0}) := by
  refine simulatable_of_pointwise fun x x' h ρ => funext fun ⟨w,hw⟩ => ?_
  have hx := h 0 0 (Finset.mem_singleton_self _)
  simp only [left, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact hx
  · rfl
  · simp only [Gadget.obs_apply, evalGate]
    exact congrArg (· ^^^ ρ 0) hx
  · simp only [Gadget.obs_apply, evalGate]
    exact congrArg (first · (ρ 0)) hx

private theorem simRight (k : ℕ) : Simulatable ((G k).obs right) (fun _ => {1}) := by
  refine simulatable_of_pointwise fun x x' h ρ => funext fun ⟨w,hw⟩ => ?_
  simp only [right, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact h 0 1 (Finset.mem_singleton_self _)
  · rfl

private theorem simMiddle (k : ℕ) : Simulatable ((G k).obs middle) (fun _ => {1}) := by
  intro x x' h
  have hy := h 0 1 (Finset.mem_singleton_self _)
  obtain ⟨E,e⟩ := matchMask (k := k) (r := 1) (fun a _ => a) 1
    (x 0 0) (x 0 1) (x' 0 0) (x' 0 1) hy
  refine sameDist_of_equiv E fun ρ => funext fun ⟨w,hw⟩ => ?_
  have ha : x 0 0 ^^^ ρ 0 = x' 0 0 ^^^ E ρ 0 := (e ρ).2.1
  simp only [middle, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hy.symm
  · simp only [Gadget.obs_apply, evalGate]
    exact ha.symm
  · simp only [Gadget.obs_apply, evalGate]
    exact congrArg₂ (fun a b : BitVec k => (a ^^^ b) - b) ha.symm hy.symm

private theorem simLast (hk : k ≤ 2) : Simulatable ((G k).obs last) (fun _ => {0}) := by
  have hm : Matches (fun u v : Run k 1 => (fun _ : Fin 1 => second u.x u.y (u.ρ 0)) =
      (fun _ => second v.x v.y (v.ρ 0))) 0 := by
    apply matchTuple
    intro x y a b e
    funext i
    rw [Subsingleton.elim i 0]
    simpa [second, BitVec.xor_right_inj, BitVec.xor_left_inj] using congrFun e 0
  intro x x' h
  have hx := h 0 0 (Finset.mem_singleton_self _)
  obtain ⟨E,e⟩ := hm (x 0 0) (x 0 1) (x' 0 0) (x' 0 1) hx
  refine sameDist_of_equiv E fun ρ => funext fun ⟨w,hw⟩ => ?_
  have he : second (x 0 0) (x 0 1) (ρ 0) = second (x' 0 0) (x' 0 1) (E ρ 0) :=
    congrFun (e ρ) 0
  simp only [last, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · simp only [Gadget.obs_apply, evalGate]
    exact he.symm
  · simp only [Gadget.obs_apply, evalGate]
    change first (x' 0 0) (E ρ 0) = first (x 0 0) (ρ 0)
    rw [hx] at he ⊢
    rw [determines hk _ (x' 0 1) (E ρ 0), determines hk _ (x 0 1) (ρ 0), he]

/-- Three explicit registers suffice with a single random word at widths up to two. -/
theorem goubinB2AReg_isRobustPINI (k t : ℕ) (hk : k ≤ 2) :
    IsRobustPINI ((goubinB2AReg k).toGadget (regInterp (wordInterp k)))
      (goubinB2AReg k).glitchExt t := by
  rw [ext_eq]
  change IsRobustPINI (G k) (ext k) t
  apply IsRobustPINI.all_orders _ t
  apply isRobustPINI_one_iff.mpr
  constructor
  · intro w
    rcases cover k w with h | h | h | h
    · exact ⟨{0}, by simp, (simLeft k).restrict_obs h⟩
    · exact ⟨{1}, by simp, (simRight k).restrict_obs h⟩
    · exact ⟨{1}, by simp, (simMiddle k).restrict_obs h⟩
    · exact ⟨{0}, by simp, (simLast hk).restrict_obs h⟩
  · intro j
    rw [Gadget.outWiresAt, Gadget.outWires, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.singleton_product_singleton, Finset.image_singleton, Finset.singleton_biUnion]
    fin_cases j
    · exact (simLast hk).restrict_obs (finalCone k)
    · exact (simRight k).restrict_obs (bCone k)

/-- The registered one-word circuit computes the conversion at every width. -/
theorem goubinB2AReg_implements (k : ℕ) :
    Implements ((goubinB2AReg k).toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s := by
  intro x ρ i
  change Fin 1 → BitVec k at ρ
  rw [Subsingleton.elim i 0]
  simp only [addEncoding, Fin.sum_univ_two, xorEncoding, xorSum_two]
  change (G k).wire (some (.gate 9)) x ρ + (G k).wire (some (.gate 2)) x ρ = _
  rw [evalGate, evalGate]
  change (second (x 0 0) (x 0 1) (ρ 0) ^^^ first (x 0 0) (ρ 0)) + (x 0 1 ^^^ ρ 0) = _
  have e := B2A.combine (k := k) ⟨x 0 0,x 0 1,![ρ 0,0]⟩
  simp [B2A.pair, B2A.masked, B2A.result, B2A.mask] at e
  rw [second, first, e, sub_add_cancel]

/-- The longest path crosses two of the three registers. -/
theorem goubinB2AReg_registers (k : ℕ) :
    (goubinB2AReg k).regCount = 3 ∧ latency (goubinB2AReg k) = 2 := by
  constructor
  · change (Finset.univ.filter fun i => isRegGate (net k) i = true).card = 3
    exact of_decide_eq_true rfl
  · have h : (net k).evalVector (depthInterpretation regCost) (fun _ => 0) =
        #v[0,1,0,0,0,1,1,1,2,2] := rfl
    change (Finset.univ.sup fun i : Fin 10 =>
      ((net k).evalVector (depthInterpretation regCost) (fun _ => 0))[i.val]) = 2
    rw [h]
    decide

end Masking.PINIMixed
