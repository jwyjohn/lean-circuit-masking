/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Composition
public import Masking.Robust.Relations
public import Masking.Security.MixedPINI.OneRand
public import Masking.Explore.PINIMixed.Cells

/-!
# Glitch-robust PINI conversions need a register

In the glitch model of `Masking.Robust.Circuit`, a probe on a combinational gate observes all
stable signals in the cone of the gate. In a circuit without registers these signals are circuit
inputs. Thus a glitch-robust 1-PINI circuit without registers computes output share `j` from the
input shares with the index `j` and from the random values only. A conversion between Boolean
masking and arithmetic masking with at least two shares of at least two bits does not have this
form.

## Main statements

* `Masking.PINIMixed.mem_glitchWire_of_no_reg`: in a program without registers, each stable
  signal of each cone is a program input.
* `Masking.PINIMixed.output_local_of_isRobustPINI`: a glitch-robust 1-PINI circuit without
  registers computes output share `j` from the input shares with the index `j` and the random
  values.
* `Masking.PINIMixed.not_implements_b2a_of_local`, `not_implements_a2b_of_local`: a gadget with
  this locality is not a correct conversion for `n ≥ 2` shares and `k ≥ 2` bits.
* `Masking.PINIMixed.one_le_regCount_of_isRobustPINI_b2a`, `one_le_regCount_of_isRobustPINI_a2b`:
  **a lower bound.** Each correct glitch-robust 1-PINI conversion with `n ≥ 2` and `k ≥ 2` has at
  least one register. The statement holds for each gate basis and each number of random values.
* `Masking.PINIMixed.goubinB2AOneRand_not_isRobustPINI`,
  `goubinA2BOneRand_not_isRobustPINI`: the two-share conversions with one random word, as
  circuits without registers, are not glitch-robust 1-PINI for `k ≥ 2`.
* `Masking.PINIMixed.IsRobustPINI.simulatable_args`: in a glitch-robust 1-PINI circuit, the
  joint value of the arguments of each combinational gate is simulatable from one share index.
  This is the obstruction for a placement of registers in a fixed netlist.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

open Cslib.Circuits Encoding

/-! ### Cones without registers -/

section Cone

variable {σ : Signature.{0}} {n g : ℕ}

/-- In a program without registers, each stable signal in the cone of a wire is a program
input. -/
theorem mem_glitchWire_of_no_reg (p : Program σ n g) (isReg : Fin g → Bool)
    (h : ∀ j, isReg j = false) {w v : Wire n g} (hv : v ∈ glitchWire p isReg w) :
    ∃ a, v = .input a := by
  induction p with
  | empty =>
    cases w with
    | input a => exact ⟨a, Finset.mem_singleton.mp hv⟩
    | gate j => exact j.elim0
  | gate p line ih =>
    have old (w : Wire n _) {v} (hv : v ∈ glitchWire (p.gate line) isReg w.castSucc) :
        ∃ a, v = .input a := by
      rw [glitchWire_castSucc] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨a, rfl⟩ := ih (fun i => isReg i.castSucc) (fun j => h _) hu
      exact ⟨a, rfl⟩
    cases w with
    | input a => exact ⟨a, Finset.mem_singleton.mp hv⟩
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate] at hv
        exact old (.gate j) hv
      | last =>
        rw [glitchWire_gate, glitchCone_last, h] at hv
        simp only [Bool.false_eq_true, ite_false] at hv
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
        rw [← glitchWire_castSucc p line isReg] at hi
        exact old _ hi

end Cone

/-! ### Locality of the outputs -/

section Local

variable {σ : Signature.{0}} {ι κ : Type*} {n : ℕ} {V : Type*}

/-- A glitch-robust 1-PINI circuit without registers computes output share `j` from the input
shares with the index `j` and from the random values. -/
theorem output_local_of_isRobustPINI [Inhabited V] [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype κ] (c : RegisterCircuit σ ι κ n n) (I : Interpretation σ V)
    (hreg : ∀ j, c.isReg j = false) (h : IsRobustPINI (c.toGadget I) c.glitchExt 1)
    (l : κ) (j : Fin n) (x x' : ι → Fin n → V) (r : Fin c.randCount → V)
    (hx : ∀ i, x i j = x' i j) :
    (c.toGadget I).output x r l j = (c.toGadget I).output x' r l j := by
  classical
  obtain ⟨B, hB, hs⟩ := h ∅ {j} (by simp)
  have hB' : B = ∅ := Finset.card_eq_zero.mp (by simpa using hB)
  subst hB'
  rw [Finset.empty_union, Finset.union_empty] at hs
  have hmem : (c.toGadget I).out l j ∈ (c.toGadget I).outWiresAt {j} :=
    (c.toGadget I).out_mem_outWires (Finset.mem_product.mpr ⟨Finset.mem_univ l, by simp⟩)
  refine c.isExtension_glitchExt I ((c.toGadget I).out l j) x x' r r (fun w hw => ?_) _
    (Finset.mem_singleton_self _)
  have hQ : w ∈ ((c.toGadget I).outWiresAt {j}).biUnion c.glitchExt :=
    Finset.mem_biUnion.mpr ⟨_, hmem, hw⟩
  rcases w with _ | v
  · rfl
  · -- The wire `v` is a program input.
    have hin : ∃ a, v = .input a := by
      rcases ho : (c.toGadget I).out l j with _ | u
      · rw [ho] at hw
        simp at hw
      · rw [ho] at hw
        obtain ⟨v', hv', he⟩ := Finset.mem_image.mp hw
        cases he
        exact mem_glitchWire_of_no_reg c.program c.isReg hreg hv'
    obtain ⟨a, rfl⟩ := hin
    cases hsrc : c.src a with
    | inl p =>
      have hp : c.inputSrc (some (.input a)) = some (p.1, p.2) := by
        simp [RegisterCircuit.inputSrc, hsrc]
      have hj := Simulatable.mem_of_input (c.isInputMap_inputSrc I) hs hQ hp
      rw [Finset.mem_singleton] at hj
      rw [c.toGadget_wire_input_share I x r a p hsrc, c.toGadget_wire_input_share I x' r a p hsrc,
        hj]
      exact hx p.1
    | inr q =>
      rw [c.toGadget_wire_input_rand I x r a q hsrc, c.toGadget_wire_input_rand I x' r a q hsrc]

end Local

/-! ### A local gadget is not a conversion -/

section Algebra

variable {n k : ℕ}

/-- The XOR sum of a tuple that is zero outside one index. -/
theorem xorSum_indicator (j₀ : Fin n) (c : BitVec k) :
    xorSum (fun j : Fin n => if j = j₀ then c else 0) = c := by
  induction n with
  | zero => exact j₀.elim0
  | succ n ih =>
    have hz : xorSum (fun _ : Fin n => (0 : BitVec k)) = 0 :=
      xorSum_map (n := n) (fun _ : BitVec k => 0) rfl (by simp) fun _ => 0
    rw [xorSum_succ]
    induction j₀ using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => if j.succ = 0 then c else (0 : BitVec k)) = fun _ => 0 :=
        funext fun j => by simp [Fin.succ_ne_zero]
      rw [h, hz]
      simp
    | succ j₀ =>
      have h : (fun j : Fin n => if j.succ = j₀.succ then c else (0 : BitVec k)) =
          fun j => if j = j₀ then c else 0 := funext fun j => by simp
      rw [h, ih]
      simp [(Fin.succ_ne_zero j₀).symm]

/-- The test input: the word `a` at the index `j₀`, the word `b` at the index `j₁`, and zero at
each other index. -/
def twoWords (j₀ j₁ : Fin n) (a b : BitVec k) : Fin 1 → Fin n → BitVec k :=
  fun _ j => if j = j₀ then a else if j = j₁ then b else 0

theorem twoWords_xor {j₀ j₁ : Fin n} (h : j₀ ≠ j₁) (a b : BitVec k) :
    xorSum (twoWords j₀ j₁ a b 0) = a ^^^ b := by
  have he : twoWords j₀ j₁ a b 0 =
      fun j => (if j = j₀ then a else 0) ^^^ (if j = j₁ then b else 0) := by
    funext j
    unfold twoWords
    by_cases h₀ : j = j₀
    · simp [h₀, h]
    · simp [h₀]
  rw [he, xorSum_xor, xorSum_indicator, xorSum_indicator]

theorem twoWords_sum {j₀ j₁ : Fin n} (h : j₀ ≠ j₁) (a b : BitVec k) :
    ∑ j, twoWords j₀ j₁ a b 0 j = a + b := by
  have he : twoWords j₀ j₁ a b 0 =
      fun j => (if j = j₀ then a else 0) + (if j = j₁ then b else 0) := by
    funext j
    unfold twoWords
    by_cases h₀ : j = j₀
    · simp [h₀, h]
    · simp [h₀]
  rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- For `k ≥ 2`, the word `1 + 1` is not zero. -/
theorem one_add_one_ne_zero (hk : 2 ≤ k) : (1 : BitVec k) + 1 ≠ 0 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 2 < 2 ^ k := by
    calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h1 : 1 % 2 ^ k = 1 := Nat.mod_eq_of_lt (by omega)
  simp [BitVec.toNat_add, h1, Nat.mod_eq_of_lt hp] at h

variable {R W : Type*}

/-- The exchange equation for a gadget with local outputs: the outputs for the four test inputs
agree in pairs at each index. -/
private theorem local_exchange {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hloc : ∀ (j : Fin n) (x x' : Fin 1 → Fin n → BitVec k) (r : R),
      (∀ i, x i j = x' i j) → G.output x r 0 j = G.output x' r 0 j)
    {j₀ j₁ : Fin n} (h : j₀ ≠ j₁) (r : R) (j : Fin n) :
    (G.output (twoWords j₀ j₁ 1 1) r 0 j = G.output (twoWords j₀ j₁ 1 0) r 0 j ∧
      G.output (twoWords j₀ j₁ 0 0) r 0 j = G.output (twoWords j₀ j₁ 0 1) r 0 j) ∨
    (G.output (twoWords j₀ j₁ 1 1) r 0 j = G.output (twoWords j₀ j₁ 0 1) r 0 j ∧
      G.output (twoWords j₀ j₁ 0 0) r 0 j = G.output (twoWords j₀ j₁ 1 0) r 0 j) := by
  by_cases hj : j = j₀
  · left
    have h₁ : j ≠ j₁ := fun e => h (hj.symm.trans e)
    exact ⟨hloc j _ _ r fun _ => by simp [twoWords, hj],
      hloc j _ _ r fun _ => by simp [twoWords, hj]⟩
  · right
    exact ⟨hloc j _ _ r fun _ => by simp [twoWords, hj],
      hloc j _ _ r fun _ => by simp [twoWords, hj]⟩

/-- A gadget that computes output share `j` from the input shares with the index `j` and the
random values is not a Boolean to arithmetic conversion, for `n ≥ 2` shares of `k ≥ 2` bits. -/
theorem not_implements_b2a_of_local [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hloc : ∀ (j : Fin n) (x x' : Fin 1 → Fin n → BitVec k) (r : R),
      (∀ i, x i j = x' i j) → G.output x r 0 j = G.output x' r 0 j) :
    ¬ Implements G (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s := by
  intro hI
  obtain ⟨r⟩ := ‹Nonempty R›
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hd (a b : BitVec k) : ∑ j, G.output (twoWords j₀ j₁ a b) r 0 j = a ^^^ b :=
    (hI (twoWords j₀ j₁ a b) r 0).trans (twoWords_xor hne a b)
  have hsum : ∑ j, G.output (twoWords j₀ j₁ 1 1) r 0 j + ∑ j, G.output (twoWords j₀ j₁ 0 0) r 0 j =
      ∑ j, G.output (twoWords j₀ j₁ 1 0) r 0 j + ∑ j, G.output (twoWords j₀ j₁ 0 1) r 0 j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases local_exchange hloc hne r j with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]
    · rw [e₁, e₂, add_comm]
  rw [hd, hd, hd, hd] at hsum
  have e₁ : (1 : BitVec k) ^^^ 1 = 0 := BitVec.xor_self
  have e₂ : (0 : BitVec k) ^^^ 0 = 0 := BitVec.xor_self
  have e₃ : (1 : BitVec k) ^^^ 0 = 1 := BitVec.xor_zero
  have e₄ : (0 : BitVec k) ^^^ 1 = 1 := BitVec.zero_xor
  rw [e₁, e₂, e₃, e₄, add_zero] at hsum
  exact one_add_one_ne_zero hk hsum.symm

/-- A gadget that computes output share `j` from the input shares with the index `j` and the
random values is not an arithmetic to Boolean conversion, for `n ≥ 2` shares of `k ≥ 2` bits. -/
theorem not_implements_a2b_of_local [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hloc : ∀ (j : Fin n) (x x' : Fin 1 → Fin n → BitVec k) (r : R),
      (∀ i, x i j = x' i j) → G.output x r 0 j = G.output x' r 0 j) :
    ¬ Implements G (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s := by
  intro hI
  obtain ⟨r⟩ := ‹Nonempty R›
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hd (a b : BitVec k) : xorSum (G.output (twoWords j₀ j₁ a b) r 0) = a + b :=
    (hI (twoWords j₀ j₁ a b) r 0).trans (twoWords_sum hne a b)
  have hsum : xorSum (G.output (twoWords j₀ j₁ 1 1) r 0) ^^^
      xorSum (G.output (twoWords j₀ j₁ 0 0) r 0) =
      xorSum (G.output (twoWords j₀ j₁ 1 0) r 0) ^^^
        xorSum (G.output (twoWords j₀ j₁ 0 1) r 0) := by
    rw [← xorSum_xor, ← xorSum_xor]
    refine congrArg xorSum (funext fun j => ?_)
    rcases local_exchange hloc hne r j with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]
    · rw [e₁, e₂, BitVec.xor_comm]
  rw [hd, hd, hd, hd] at hsum
  have e₁ : ((1 : BitVec k) + 0) ^^^ (0 + 1) = 0 := by simp
  have e₂ : ((1 : BitVec k) + 1) ^^^ (0 + 0) = 1 + 1 := by simp
  rw [e₁, e₂] at hsum
  exact one_add_one_ne_zero hk hsum

end Algebra

/-! ### The lower bound on the registers -/

section Bound

variable {σ : Signature.{0}} {n k : ℕ}

/-- If the register count is zero, no gate is a register. -/
theorem isReg_eq_false_of_regCount {ι κ : Type*} {nI nO : ℕ}
    (c : RegisterCircuit σ ι κ nI nO) (h : c.regCount = 0) (j : Fin c.size) :
    c.isReg j = false := by
  by_contra hj
  have hm : j ∈ Finset.univ.filter fun j => c.isReg j = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa using hj⟩
  rw [RegisterCircuit.regCount, Finset.card_eq_zero] at h
  rw [h] at hm
  simp at hm

/-- A correct Boolean to arithmetic conversion without registers, for `n ≥ 2` shares of `k ≥ 2`
bits, is not glitch-robust 1-PINI. The gate basis and the number of random values are
arbitrary. -/
theorem not_isRobustPINI_b2a_of_no_reg (c : RegisterCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) (hreg : ∀ j, c.isReg j = false) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hI : Implements (c.toGadget I) (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s) :
    ¬ IsRobustPINI (c.toGadget I) c.glitchExt 1 := by
  intro h
  have : Nontrivial (BitVec k) := ⟨⟨1 + 1, 0, one_add_one_ne_zero hk⟩⟩
  exact not_implements_b2a_of_local hn hk
    (fun j x x' r hx => output_local_of_isRobustPINI c I hreg h 0 j x x' r hx) hI

/-- A correct arithmetic to Boolean conversion without registers, for `n ≥ 2` shares of `k ≥ 2`
bits, is not glitch-robust 1-PINI. -/
theorem not_isRobustPINI_a2b_of_no_reg (c : RegisterCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) (hreg : ∀ j, c.isReg j = false) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hI : Implements (c.toGadget I) (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s) :
    ¬ IsRobustPINI (c.toGadget I) c.glitchExt 1 := by
  intro h
  have : Nontrivial (BitVec k) := ⟨⟨1 + 1, 0, one_add_one_ne_zero hk⟩⟩
  exact not_implements_a2b_of_local hn hk
    (fun j x x' r hx => output_local_of_isRobustPINI c I hreg h 0 j x x' r hx) hI

/-- **Lower bound.** Each correct glitch-robust 1-PINI Boolean to arithmetic conversion with
`n ≥ 2` shares of `k ≥ 2` bits has at least one register. -/
theorem one_le_regCount_of_isRobustPINI_b2a (c : RegisterCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hI : Implements (c.toGadget I) (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s)
    (h : IsRobustPINI (c.toGadget I) c.glitchExt 1) : 1 ≤ c.regCount := by
  by_contra h0
  exact not_isRobustPINI_b2a_of_no_reg c I
    (isReg_eq_false_of_regCount c (by omega)) hn hk hI h

/-- **Lower bound.** Each correct glitch-robust 1-PINI arithmetic to Boolean conversion with
`n ≥ 2` shares of `k ≥ 2` bits has at least one register. -/
theorem one_le_regCount_of_isRobustPINI_a2b (c : RegisterCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hI : Implements (c.toGadget I) (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s)
    (h : IsRobustPINI (c.toGadget I) c.glitchExt 1) : 1 ≤ c.regCount := by
  by_contra h0
  exact not_isRobustPINI_a2b_of_no_reg c I
    (isReg_eq_false_of_regCount c (by omega)) hn hk hI h

/-- The two-share Boolean to arithmetic conversion with one random word, as a circuit without
registers, is not glitch-robust 1-PINI for `k ≥ 2`. The standard notion holds
(`Masking.goubinB2AOneRand_isPINI`). -/
theorem goubinB2AOneRand_not_isRobustPINI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsRobustPINI ((goubinB2AOneRand k).toGadget (wordInterp k))
      (goubinB2AOneRand k).combinational.glitchExt 1 :=
  not_isRobustPINI_b2a_of_no_reg (goubinB2AOneRand k).combinational (wordInterp k)
    (fun _ => rfl) le_rfl hk (goubinB2AOneRand_implements k)

/-- The two-share arithmetic to Boolean conversion with one random word, as a circuit without
registers, is not glitch-robust 1-PINI for `k ≥ 2`. The standard notion holds
(`Masking.goubinA2BOneRand_isPINI`). -/
theorem goubinA2BOneRand_not_isRobustPINI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsRobustPINI ((goubinA2BOneRand k).toGadget (wordInterp k))
      (goubinA2BOneRand k).combinational.glitchExt 1 :=
  not_isRobustPINI_a2b_of_no_reg (goubinA2BOneRand k).combinational (wordInterp k)
    (fun _ => rfl) le_rfl hk (goubinA2BOneRand_implements k)

end Bound

/-! ### The arguments of a combinational gate -/

section Args

variable {σ : Signature.{0}} {ι κ : Type*} {n : ℕ} {V : Type*}

/-- In a glitch-robust 1-PINI circuit, the joint value of the arguments of each combinational
gate is simulatable from one share index. A probe on the gate observes the cones of all its
arguments, and the cone of a wire determines the value of the wire. Thus no placement of
registers on other wires can repair a gate with arguments that fail this condition. -/
theorem IsRobustPINI.simulatable_args [Inhabited V] [Fintype V] [DecidableEq V] [Fintype κ]
    {c : RegisterCircuit σ ι κ n n} {I : Interpretation σ V}
    (h : IsRobustPINI (c.toGadget I) c.glitchExt 1) (j : Fin c.size) (hj : c.isReg j = false) :
    ∃ B : Finset (Fin n), B.card ≤ 1 ∧
      Simulatable ((c.toGadget I).obs
        (Finset.univ.image fun i => some ((c.program.lines j).wires i))) (fun _ => B) := by
  obtain ⟨B, hB, hs⟩ := (isRobustPINI_one_iff.mp h).1 (some (.gate j))
  refine ⟨B, hB, hs.of_determines ?_⟩
  rw [c.glitchExt_of_not_isReg j hj]
  have hd := Gadget.Determines.biUnion (G := c.toGadget I) (c.isExtension_glitchExt I)
    (Finset.univ.image fun i => some ((c.program.lines j).wires i))
  rw [Finset.image_biUnion,
    show (Finset.univ.image fun i => some ((c.program.lines j).wires i)).biUnion
      (fun w => ({w} : Finset _)) = _ from Finset.biUnion_singleton_eq_self] at hd
  exact hd

end Args

end PINIMixed

end Masking
