/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Synthesis
public import Masking.Complexity.LowerBound
public import Masking.LowerBounds.AndCount.Addition

/-!
# Multiplicative complexity

The multiplicative complexity of a Boolean function is the smallest number of AND gates of a
circuit over the basis (constants, NOT, XOR, AND) that computes the function.

This file gives the definition, rules to construct programs with a known number of AND gates, and
the exact value for the addition of two words.

## Main definitions

* `Masking.multiplicativeComplexity F`: the smallest number of AND gates, as a value in `ℕ∞`.
* `Masking.HasAndProgram a S`: some program with exactly `a` AND gates computes each function of
  the set `S` on a wire.

## Main statements

* `Masking.le_multiplicativeComplexity_of_not_hasXorDegreeLE`: the degree bound.
* `Masking.multiplicativeComplexity_addBits`: the value for the addition modulo `2 ^ k` is
  `k - 1`. The lower bound comes from the degree. The upper bound comes from a ripple-carry adder
  that has one AND gate for each carry.

## Implementation notes

The composition of programs (`Program.append`) and the set of the functions on the wires of a
program (`available`) are declarations of CSLib. The notion `Synthesis` of CSLib gives an upper
bound for the number of all gates. `HasAndProgram` gives the exact number of AND gates.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {n m N a : ℕ}

/-! ### Programs with a known number of AND gates -/

/-- The composition of two programs adds the numbers of AND gates. -/
theorem andGates_append {g₁ g₂ : ℕ} (p : Program boolSignature n g₁) (feed : Fin N → Wire n g₁)
    (q : Program boolSignature N g₂) : andGates (p.append feed q) = andGates p + andGates q := by
  induction q with
  | empty => rfl
  | gate q line ih =>
    rw [Program.append, andGates_gate, andGates_gate, ih, Nat.add_assoc]
    rfl

/-- Some program with exactly `a` AND gates computes each function of the set `S` on a wire. -/
def HasAndProgram (a : ℕ) (S : Set ((Fin n → Bool) → Bool)) : Prop :=
  ∃ (g : ℕ) (p : Program boolSignature n g), andGates p = a ∧ S ⊆ available boolInterp p

namespace HasAndProgram

variable {S T : Set ((Fin n → Bool) → Bool)} {f f' : (Fin n → Bool) → Bool}

/-- The empty program computes the input bits. -/
theorem inputs (n : ℕ) : HasAndProgram 0 (Cslib.Circuits.inputs n) :=
  ⟨0, .empty, rfl, inputs_subset_available _⟩

/-- A program for a set computes each subset also. -/
theorem mono (h : HasAndProgram a S) (hT : T ⊆ S) : HasAndProgram a T := by
  obtain ⟨g, p, hp, hS⟩ := h
  exact ⟨g, p, hp, hT.trans hS⟩

/-- Add one gate on functions that the program computes. -/
theorem gate (h : HasAndProgram a S) (op : BoolOp)
    (args : Fin (boolSignature.Arity op) → (Fin n → Bool) → Bool) (hargs : ∀ i, args i ∈ S) :
    HasAndProgram (a + if op.IsXorAffine then 0 else 1)
      (insert (fun x => boolInterp op fun i => args i x) S) := by
  obtain ⟨g, p, rfl, hS⟩ := h
  choose wires hw using fun i => mem_available.mp (hS (hargs i))
  refine ⟨g + 1, p.gate ⟨op, wires⟩, andGates_gate _ _, fun f hf => mem_available.mpr ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · refine ⟨.gate (Fin.last g), fun x => ?_⟩
    refine (Program.eval_gate_last p _ boolInterp x).trans ?_
    exact congrArg (boolInterp op) (funext fun i => hw i x)
  · obtain ⟨w, hw⟩ := mem_available.mp (hS hf)
    exact ⟨w.castSucc, fun x => (p.trace_gate_castSucc _ _ x w).trans (hw x)⟩

/-- Add a constant. -/
theorem const (h : HasAndProgram a S) (b : Bool) : HasAndProgram a (insert (fun _ => b) S) :=
  h.gate (.const b) (fun i => i.elim0) (fun i => i.elim0)

/-- Add an XOR gate. The number of AND gates does not change. -/
theorem xor (h : HasAndProgram a S) (hf : f ∈ S) (hf' : f' ∈ S) :
    HasAndProgram a (insert (fun x => f x ^^ f' x) S) :=
  h.gate .xor (fun i => if i = 0 then f else f') (fun i => by
    dsimp only
    split <;> assumption)

/-- Add an AND gate. -/
theorem and (h : HasAndProgram a S) (hf : f ∈ S) (hf' : f' ∈ S) :
    HasAndProgram (a + 1) (insert (fun x => f x && f' x) S) :=
  h.gate .and (fun i => if i = 0 then f else f') (fun i => by
    dsimp only
    split <;> assumption)

/-- Add the XOR of a list of functions. The number of AND gates does not change. -/
theorem xorList (h : HasAndProgram a S) (l : List ((Fin n → Bool) → Bool))
    (hl : ∀ f ∈ l, f ∈ S) :
    HasAndProgram a (insert (fun x => (l.map fun f => f x).foldr Bool.xor false) S) := by
  induction l with
  | nil => exact h.const false
  | cons f l ih =>
    have h := ih fun f' hf' => hl f' (List.mem_cons_of_mem _ hf')
    refine (h.xor (Set.mem_insert_of_mem _ (hl f List.mem_cons_self))
      (Set.mem_insert _ S)).mono ?_
    exact Set.insert_subset_insert (Set.subset_insert _ _)

/-- Add the XOR of each list of a finite family of lists of functions. -/
theorem xorFamily (h : HasAndProgram a S) (F : Fin m → List ((Fin n → Bool) → Bool))
    (hF : ∀ j, ∀ f ∈ F j, f ∈ S) :
    HasAndProgram a (S ∪ Set.range fun j x => ((F j).map fun f => f x).foldr Bool.xor false) := by
  induction m with
  | zero => exact h.mono (by simp)
  | succ m ih =>
    have h := (ih (fun j => F j.castSucc) fun j => hF _).xorList (F (Fin.last m))
      fun f hf => Set.mem_union_left _ (hF _ f hf)
    refine h.mono (Set.union_subset ?_ ?_)
    · exact Set.subset_union_left.trans (Set.subset_insert _ _)
    · rintro _ ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => exact Set.mem_insert _ _
      | cast j => exact Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨j, rfl⟩)

/-- Run a program `q` on functions of the set. The numbers of AND gates add. -/
theorem substitute {g : ℕ} (h : HasAndProgram a S) (q : Program boolSignature N g)
    (s : Fin N → (Fin n → Bool) → Bool) (hs : ∀ i, s i ∈ S) :
    HasAndProgram (a + andGates q)
      (S ∪ Set.range fun w x => q.trace boolInterp (fun i => s i x) w) := by
  obtain ⟨g₁, p, rfl, hS⟩ := h
  choose feed hfeed using fun i => mem_available.mp (hS (hs i))
  refine ⟨g₁ + g, p.append feed q, andGates_append p feed q, ?_⟩
  rintro f (hf | ⟨w, rfl⟩) <;> refine mem_available.mpr ?_
  · obtain ⟨w, hw⟩ := mem_available.mp (hS hf)
    exact ⟨w.castAdd g, fun x => (p.trace_append_castAdd feed _ x q w).trans (hw x)⟩
  · refine ⟨Program.appendedWire feed w, fun x => ?_⟩
    rw [Program.trace_append_appendedWire]
    exact congrArg (q.trace boolInterp · w) (funext fun i => hfeed i x)

/-- Select the outputs of a circuit from the functions of the set. -/
theorem exists_circuit (h : HasAndProgram a S) (F : (Fin n → Bool) → Fin m → Bool)
    (hF : ∀ j, (fun x => F x j) ∈ S) :
    ∃ C : Circuit boolSignature n m, andGates C.program = a ∧ C.Computes boolInterp F := by
  obtain ⟨g, p, hp, hS⟩ := h
  choose outs houts using fun j => mem_available.mp (hS (hF j))
  exact ⟨⟨p, outs⟩, hp, fun x => funext fun j => houts j x⟩

/-- The degree bound for a function of the set. -/
theorem hasXorDegreeLE (h : HasAndProgram a S) (hf : f ∈ S) :
    HasXorDegreeLE (a + 1) (bitFn f) := by
  obtain ⟨g, p, rfl, hS⟩ := h
  obtain ⟨w, hw⟩ := mem_available.mp (hS hf)
  rw [← show (fun x => p.trace boolInterp x w) = f from funext hw]
  exact hasXorDegreeLE_wire p w

end HasAndProgram

/-! ### Multiplicative complexity -/

/-- The multiplicative complexity of a Boolean function with `m` output bits: the smallest number
of AND gates of a circuit over (constants, NOT, XOR, AND) that computes the function. -/
noncomputable def multiplicativeComplexity (F : (Fin n → Bool) → Fin m → Bool) : ℕ∞ :=
  minCost (fun C : Circuit boolSignature n m => C.Computes boolInterp F)
    fun C => andGates C.program

/-- A lower bound for the multiplicative complexity is a lower bound for each circuit. -/
theorem le_multiplicativeComplexity_iff {F : (Fin n → Bool) → Fin m → Bool} {b : ℕ∞} :
    b ≤ multiplicativeComplexity F ↔
      ∀ C : Circuit boolSignature n m, C.Computes boolInterp F → b ≤ andGates C.program :=
  le_minCost_iff

/-- Each circuit gives an upper bound for the multiplicative complexity. -/
theorem multiplicativeComplexity_le {F : (Fin n → Bool) → Fin m → Bool}
    {C : Circuit boolSignature n m} (h : C.Computes boolInterp F) :
    multiplicativeComplexity F ≤ andGates C.program :=
  minCost_le (cost := fun C : Circuit boolSignature n m => andGates C.program) h

/-- The degree bound: if the degree of `F` is not at most `d`, then the multiplicative complexity
is at least `d`. -/
theorem le_multiplicativeComplexity_of_not_hasXorDegreeLE {F : (Fin n → Bool) → Fin m → Bool}
    {d : ℕ} (h : ¬ HasXorDegreeLE d (wordFn F)) : (d : ℕ∞) ≤ multiplicativeComplexity F := by
  refine le_multiplicativeComplexity_iff.mpr fun C hC => ?_
  by_contra hd
  have hd : andGates C.program + 1 ≤ d := by
    rw [not_le] at hd
    exact_mod_cast hd
  exact h ((hasXorDegreeLE_of_computes hC).mono hd)

/-! ### The ripple-carry adder -/

/-- The carry recursion with one AND gate. -/
private theorem carry_succ_one_and {k : ℕ} (x y : BitVec k) (i : ℕ) :
    BitVec.carry (i + 1) x y false =
      (((x.getLsbD i ^^ BitVec.carry i x y false) && (y.getLsbD i ^^ BitVec.carry i x y false)) ^^
        BitVec.carry i x y false) := by
  rw [carry_succ_eq_majority]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

/-- A program with `i` AND gates computes the carries into the positions `0, …, i`. -/
private theorem hasAndProgram_carry (k i : ℕ) (hi : i < k) :
    ∃ S : Set ((Fin (k + k) → Bool) → Bool), HasAndProgram i S ∧ inputs (k + k) ⊆ S ∧
      ∀ j ≤ i, (fun z => BitVec.carry j (BitVec.ofFnLE fun b => z (Fin.castAdd k b))
        (BitVec.ofFnLE fun b => z (Fin.natAdd k b)) false) ∈ S := by
  induction i with
  | zero =>
    refine ⟨_, (HasAndProgram.inputs (k + k)).const false, Set.subset_insert _ _, ?_⟩
    intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp only [BitVec.carry_zero]
    exact Set.mem_insert _ _
  | succ i ih =>
    have hi' : i < k := Nat.lt_of_succ_lt hi
    obtain ⟨S, hS, hin, hc⟩ := ih hi'
    have hx : (fun z : Fin (k + k) → Bool => z (Fin.castAdd k ⟨i, hi'⟩)) ∈ S := hin ⟨_, rfl⟩
    have hy : (fun z : Fin (k + k) → Bool => z (Fin.natAdd k ⟨i, hi'⟩)) ∈ S := hin ⟨_, rfl⟩
    have h₁ := hS.xor hx (hc i le_rfl)
    have h₂ := h₁.xor (Set.mem_insert_of_mem _ hy) (Set.mem_insert_of_mem _ (hc i le_rfl))
    have h₃ := h₂.and (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
    have h₄ := h₃.xor (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hc i le_rfl))))
    have keep {f : (Fin (k + k) → Bool) → Bool} (hf : f ∈ S) {f₁ f₂ f₃ f₄} :
        f ∈ insert f₄ (insert f₃ (insert f₂ (insert f₁ S))) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ hf)))
    refine ⟨_, h₄, fun f hf => keep (hin hf), fun j hj => ?_⟩
    rcases Nat.le_succ_iff.mp hj with hj | rfl
    · exact keep (hc j hj)
    · convert Set.mem_insert _ _ using 1
      funext z
      rw [carry_succ_one_and]
      simp [hi']

/-- The ripple-carry adder: a circuit with `k - 1` AND gates computes the addition modulo
`2 ^ k`. -/
theorem exists_circuit_addBits (k : ℕ) :
    ∃ C : Circuit boolSignature (k + k) k,
      andGates C.program = k - 1 ∧ C.Computes boolInterp (addBits k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (HasAndProgram.inputs 0).exists_circuit _ fun j => j.elim0
  obtain ⟨S, hS, hin, hc⟩ := hasAndProgram_carry k (k - 1) (by omega)
  let F (j : Fin k) : List ((Fin (k + k) → Bool) → Bool) :=
    [fun z => z (Fin.castAdd k j), fun z => z (Fin.natAdd k j), fun z =>
      BitVec.carry j (BitVec.ofFnLE fun b => z (Fin.castAdd k b))
        (BitVec.ofFnLE fun b => z (Fin.natAdd k b)) false]
  refine (hS.xorFamily F ?_).exists_circuit _ fun j => ?_
  · intro j f hf
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hin ⟨_, rfl⟩
    · exact hin ⟨_, rfl⟩
    · exact hc j (by omega)
  · refine Set.mem_union_right _ ⟨j, ?_⟩
    funext z
    simp only [F, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.xor_false]
    change _ = (_ + _ : BitVec k)[j.val]
    rw [← BitVec.getLsbD_eq_getElem j.isLt, getLsbD_add_eq_carry _ _ _ j.isLt]
    simp

/-- **The multiplicative complexity of the addition modulo `2 ^ k` is `k - 1`.** -/
theorem multiplicativeComplexity_addBits (k : ℕ) :
    multiplicativeComplexity (addBits k) = (k - 1 : ℕ) := by
  apply le_antisymm
  · obtain ⟨C, hC, h⟩ := exists_circuit_addBits k
    exact hC ▸ multiplicativeComplexity_le h
  · exact le_multiplicativeComplexity_iff.mpr fun C h => by
      exact_mod_cast le_andGates_of_computes_addBits h

end Masking
