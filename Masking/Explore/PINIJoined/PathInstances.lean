/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompiledPaths

/-!
# Single circuits for word addition and residue addition

The word construction covers all four pairs of registered conversion
trees. The residue construction uses interval trees on both operands.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv PINIModQ Pipeline

variable {n k q : ℕ}

/-- Each of the four path budgets is attained by one registered circuit.
The direct adder comparison therefore also holds for the actual depth. -/
theorem compiled_paths {B A : RegisteredConversion n k}
    (hb : B = robustRecB2A n k ∨ B = robustKsB2A n k)
    (ha : A = robustRecA2B n k ∨ A = robustKsA2B n k) :
    DirectSavings n k (registeredBudget B A) ∧
    ∃ c : SumCircuit n k, Compiled c (registeredBudget B A) ∧
      Implements (c.toGadget (regInterp (wordInterp k)))
        (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) ∧
      Implements ((eraseRegisters c).toGadget (wordInterp k))
        (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) := by
  refine ⟨(registered_paths hb ha).2,?_⟩
  obtain ⟨F,ef,hf⟩ : ∃ F : Stage n k (Fin 1) (Fin 1), B = F.circuit ∧
      Implements (F.circuit.toGadget (regInterp (wordInterp k)))
        (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) := by
    rcases hb with rfl | rfl
    · refine ⟨MaskedSum.intervalConversion n k, Stage.indexedCircuit_eq _,?_⟩
      rw [← Stage.indexedCircuit_eq]
      exact robustRecB2A_implements n k
    · exact ⟨MaskedSum.conversion n k,rfl,robustKsB2A_implements n k⟩
  obtain ⟨H,eh,hh⟩ : ∃ H : Stage n k (Fin 1) (Fin 1), A = H.circuit ∧
      Implements (H.circuit.toGadget (regInterp (wordInterp k)))
        (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) := by
    rcases ha with rfl | rfl
    · refine ⟨(Interval.convert n k (0 : Fin 1)).box.stage,Stage.indexedCircuit_eq _,?_⟩
      rw [← Stage.indexedCircuit_eq]
      exact robustRecA2B_implements n k
    · exact ⟨(Tree.convert n k (0 : Fin 1)).stage,rfl,robustKsA2B_implements n k⟩
  rw [ef,eh]
  have e := Path.word_implements F H hf hh
  exact ⟨Path.word F H,Path.word_budget F H,e,eraseRegisters_implements e⟩

/-- Canonical sum for two inputs whose individual shares are below q. -/
def ResidueSum {R W : Type} (q : ℕ) (c : Gadget (Fin 2) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ x r i, ResidueShares q (x 0) → ResidueShares q (x 1) →
    (xorSum (c.output x r i)).toNat =
      ((∑ j, (x 0 j).toNat) + ∑ j, (x 1 j).toNat) % q

/-- The stage compiler preserves the sum of the two residue sharings. -/
theorem Path.residue_sum (F : Stage n k (Fin 1) (Fin 1)) (C : Stage n k (Fin 2) (Fin 1))
    (hq : 0 < q)
    (hf : FromResidues q (F.circuit.toGadget (regInterp (wordInterp k))))
    (hc : CorrectSum (C.circuit.toGadget (regInterp (wordInterp k))) q) :
    ResidueSum q ((Path.join F C).circuit.toGadget (regInterp (wordInterp k))) := by
  intro x r i hx hy
  let t := splitTape (Path.inputs F).r C.r r
  let y := (Path.inputs F).run x t.1
  have e (j : Fin 2) : (xorSum (y j)).toNat = (∑ l, (x j l).toNat) % q := by
    obtain ⟨u,h⟩ := Path.operands F x t.1 j
    have hj : ResidueShares q (x j) := by fin_cases j <;> assumption
    have v := hf (fun _ => x j) u 0 hj
    rw [F.output,← h] at v
    exact v
  have b := hc y t.2 i (fun j => (e j).trans_lt (Nat.mod_lt _ hq))
  rw [C.output,e,e,← Nat.add_mod] at b
  exact (congrArg (fun z => (xorSum z).toNat) ((Path.join F C).output x r i)).trans b

/-- One registered circuit for the path with two interval conversions. -/
def intervalSum (n k q : ℕ) : SumCircuit n k :=
  (Path.join (RegInterval.root n k q).box.stage (RegSum.add n k q).stage).circuit

/-- Erasure preserves the canonical residue sum at every input and tape. -/
theorem ResidueSum.erase (c : SumCircuit n k)
    (h : ResidueSum q (c.toGadget (regInterp (wordInterp k)))) :
    ResidueSum q ((eraseRegisters c).toGadget (wordInterp k)) := by
  intro x r i hx hy
  rw [erased_output c]
  exact h x r i hx hy

private theorem modulus_aux (c : SumCircuit n k)
    (F : Stage n k (Fin 1) (Fin 1)) (C : Stage n k (Fin 2) (Fin 1))
    (hf : robustRecA2BQ n k q = F.circuit) (hc : robustAddQ n k q = C.circuit)
    (he : c = (Path.join F C).circuit) :
    Compiled c (residueBudget (robustRecA2BQ n k q) q) ∧
    (0 < q → (n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k) →
      ResidueSum q (c.toGadget (regInterp (wordInterp k))) ∧
      ResidueSum q ((eraseRegisters c).toGadget (wordInterp k))) := by
  subst c
  constructor
  · unfold residueBudget
    rw [hf,hc]
    exact Path.compile F C
  · intro hq hw
    obtain ⟨u,v,_⟩ := ((interval_modulus n k q).2 hq).mpr hw
    rw [hf] at u
    rw [hc] at v
    have h := Path.residue_sum F C hq u v
    exact ⟨h,ResidueSum.erase (Path.join F C).circuit h⟩

/-- Register depth, counts and security hold without a width condition.
On the common domain of the cells both programs return the canonical sum. -/
theorem compiled_modulus (n k q : ℕ) :
    let c := intervalSum n k q
    Compiled c (residueBudget (robustRecA2BQ n k q) q) ∧
    (0 < q → (n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k) →
      ResidueSum q (c.toGadget (regInterp (wordInterp k))) ∧
      ResidueSum q ((eraseRegisters c).toGadget (wordInterp k))) := by
  exact modulus_aux (intervalSum n k q) (RegInterval.root n k q).box.stage
    (RegSum.add n k q).stage (Stage.indexedCircuit_eq _) rfl rfl

end Masking.PINIJoined
