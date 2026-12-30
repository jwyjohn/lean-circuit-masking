/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Words

/-!
# Counting ports in the output cones

Assign a source label to every wire. A constant uses the base label
even though its support is empty. A binary gate keeps the first
argument's label and records the XOR of the two label colors. If two colorings
have the same stored bits, agreement on a representative implies
agreement on every port supporting the wire.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits

/-- Word circuits with n plus one shares on each side. -/
abbrev UnaryCircuit (n k : ℕ) :=
  MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1)

namespace PortCount

variable {n k N g : ℕ} {α : Type}

/-- Count only gates that have two arguments. -/
def binary (o : WordOp k) := decide ((wordSignature k).Arity o = 2)

/-- At most two new input positions per gate can enter the program. -/
theorem fanIn (p : Program (wordSignature k) N g) :
    ∃ S : Finset (Fin N), S.card ≤ 2*g ∧ ∀ j, p.wireSupport (.gate j) ⊆ S := by
  induction p with
  | empty => exact ⟨∅,by simp,fun i => i.elim0⟩
  | @gate g p l ih =>
    obtain ⟨S,hs,hi⟩ := ih
    let A (i) := match l.wires i with
      | .input u => ({u} : Finset (Fin N))
      | .gate _ => ∅
    let T := Finset.univ.biUnion A
    have ht : T.card ≤ 2 := by
      calc
        _ ≤ ∑ i, (A i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin ((wordSignature k).Arity l.op), 1 := by
          apply Finset.sum_le_sum
          intro i _
          unfold A
          cases l.wires i <;> simp
        _ ≤ 2 := by simp; cases l.op <;> simp
    refine ⟨S ∪ T,(Finset.card_union_le _ _).trans (by omega),?_⟩
    intro j
    induction j using Fin.lastCases with
    | cast i =>
      rw [show Wire.gate i.castSucc = (Wire.gate i : Wire N g).castSucc from rfl,
        Program.wireSupport_gate_castSucc]
      exact (hi i).trans Finset.subset_union_left
    | last =>
      rw [Program.wireSupport_gate_last]
      intro i he
      obtain ⟨u,hu⟩ := Line.mem_inputSupport.mp he
      cases e : l.wires u with
      | gate j =>
        rw [e] at hu
        exact Finset.mem_union_left _ (hi j hu)
      | input j =>
        rw [e,Program.wireSupport_input] at hu
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u,Finset.mem_univ _,by simpa [A,e] using hu⟩)

private theorem one_bit (o : WordOp k) (base : α)
    (a : Fin ((wordSignature k).Arity o) → α) :
    ∃ x : α, ∃ f : (α → Bool) → Fin (if binary o then 1 else 0) → Bool,
      ∀ p q, f p = f q → ∀ i, p x = q x ↔ p (a i) = q (a i) := by
  cases o
  · exact ⟨base,fun _ => Fin.elim0,fun _ _ _ i => i.elim0⟩
  all_goals
    first
    | exact ⟨a 0,fun _ => Fin.elim0,fun _ _ _ i => by rw [Subsingleton.elim i 0]⟩
    | refine ⟨a 0,fun p _ => p (a 0) ^^ p (a 1),?_⟩
      intro p q he i
      have e := congrFun he (0 : Fin 1)
      fin_cases i
      · exact Iff.rfl
      · exact (by decide : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → (x = z ↔ y = t)) _ _ _ _ e

/-- One color bit per binary gate suffices to propagate equality to the ports. -/
theorem colors (p : Program (wordSignature k) N g) (src : Fin N → α) (base : α) :
    ∃ rep : Wire N g → α, ∃ code : (α → Bool) → Fin (countOps p binary) → Bool,
      ∀ u v, code u = code v → ∀ w, ∀ i ∈ p.wireSupport w,
        u (rep w) = v (rep w) ↔ u (src i) = v (src i) := by
  induction p with
  | empty =>
    refine ⟨fun w => w.elim src Fin.elim0,fun _ => Fin.elim0,?_⟩
    rintro u v _ (i | j) l hl
    · rw [Finset.mem_singleton.mp (by simpa using hl : l ∈ ({i} : Finset (Fin N)))]
      exact Iff.rfl
    · exact j.elim0
  | @gate g p l ih =>
    obtain ⟨r,c,hc⟩ := ih
    obtain ⟨z,f,hf⟩ := one_bit l.op base fun j => r (l.wires j)
    rw [countOps_gate]
    refine ⟨fun w => Wire.lastCases z r w,fun u => Fin.append (c u) (f u),?_⟩
    intro u v he w
    have h₁ : c u = c v := by
      funext i
      simpa using congrFun he (Fin.castAdd _ i)
    have h₂ : f u = f v := by
      funext i
      simpa using congrFun he (Fin.natAdd _ i)
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc]
      simpa only [show Wire.lastCases (motive := fun _ => α) z r w.castSucc = r w by
        cases w <;> simp [Wire.lastCases]] using hc u v h₁ w
    | last =>
      rw [Program.wireSupport_gate_last]
      intro i hi
      obtain ⟨j,hj⟩ := Line.mem_inputSupport.mp hi
      simp only [Wire.lastCases,Fin.lastCases_last]
      exact (hf u v h₂ j).trans (hc u v h₁ _ i hj)

/-- Source labels distinguish input shares from random words. -/
abbrev Source (n m : ℕ) := (Fin 1 × Fin (n+1)) ⊕ Fin m

variable (c : UnaryCircuit n k)

/-- The random words in the union of the output supports. -/
noncomputable def live : Finset (Fin c.randCount) := by
  classical
  exact Finset.univ.filter fun r => ∃ j w, c.out 0 j = some w ∧
    ∃ i ∈ c.program.wireSupport w, c.src i = .inr r

/-- Tapes that agree on all live ports give identical outputs. -/
theorem agree (x : Fin 1 → Fin (n+1) → BitVec k) (s t : Fin c.randCount → BitVec k)
    (h : ∀ i ∈ live c, s i = t i) :
    (c.toGadget (wordInterp k)).output x s 0 = (c.toGadget (wordInterp k)).output x t 0 := by
  funext j
  simp only [Gadget.output_apply,MaskedCircuit.toGadget_out]
  cases e : c.out 0 j with
  | none => rfl
  | some w =>
    apply Program.trace_congr
    intro i hi
    unfold MaskedCircuit.inputVec
    cases he : c.src i with
    | inl => rfl
    | inr r =>
      exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,w,e,i,hi,he⟩)

end PortCount

end Masking.PINILimits
