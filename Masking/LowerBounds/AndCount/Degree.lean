/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Batteries.Data.BitVec.Lemmas
public import Masking.Foundations.XorAffine
public import Masking.Complexity.Measures

/-!
# The degree bound for AND gates

A wire of a bit-level program with `c` AND gates computes a Boolean function of algebraic degree
at most `c + 1` in the input bits.
Thus a function of degree `d` needs at least `d - 1` AND gates.

The degree is the notion `Masking.HasXorDegreeLE` of the library: all XOR-derivatives of
order `d + 1` are zero.

## Main definitions

* `Masking.andGates p`: the number of AND gates of a bit-level program.
* `Masking.bitFn f`: a Boolean function `(Fin n → Bool) → Bool` as a function
  `BitVec n → BitVec 1`. The notion `HasXorDegreeLE` applies to it.

## Main statements

* `Masking.HasXorDegreeLE.xor`, `Masking.HasXorDegreeLE.and`, `Masking.HasXorDegreeLE.comp_affine`:
  the degree of a XOR, of an AND, and of a composition with an XOR-affine map.
* `Masking.hasXorDegreeLE_wire`: each wire of a program has degree at most `andGates p + 1`.

## The proof

A gate-by-gate bound does not give the result: an AND gate can add the degrees of its two
arguments, and this gives an exponential bound.
The proof uses a stronger statement (`Masking.hasXorDegreeLE_prod_wires`):
a product of `m` wires has degree at most `m + c`.
The proof is an induction on the program.
If the last gate is `a ∧ b`, then a product of the last wire and `m - 1` old wires is a product of
`m + 1` old wires. The old program has `c - 1` AND gates. The sum does not change.
If the last gate is `a ⊕ b`, then the product is the XOR of two products of `m` old wires.

## References

* M. G. Find, D. Smith-Tone, M. Sönmez Turan, *The Number of Boolean Functions with Multiplicative
  Complexity 2*. Section 2 states the degree bound as a known fact. The proof here is not from
  that paper.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k l m n d e : ℕ}

/-! ### Closure properties of the degree -/

/-- The last direction of the list is the first derivative that `xorDerivs` takes. -/
theorem xorDerivs_concat (as : List (BitVec k)) (a : BitVec k) (f : BitVec k → BitVec m) :
    xorDerivs (as ++ [a]) f = xorDerivs as (xorDeriv a f) := by
  simp [xorDerivs]

/-- The degree is at most `d + 1` exactly when each derivative has degree at most `d`. -/
theorem hasXorDegreeLE_succ_iff (f : BitVec k → BitVec m) :
    HasXorDegreeLE (d + 1) f ↔ ∀ a, HasXorDegreeLE d (xorDeriv a f) := by
  refine ⟨fun h a => h.xorDeriv a, fun h as ha x => ?_⟩
  have hne : as ≠ [] := by
    rintro rfl
    simp at ha
  rw [← List.dropLast_append_getLast hne, xorDerivs_concat]
  exact h _ _ (by simp [ha]) x

/-- A constant function has degree at most `d` for each `d`. -/
theorem hasXorDegreeLE_const (d : ℕ) (c : BitVec m) :
    HasXorDegreeLE d (fun _ : BitVec k => c) :=
  ((hasXorDegreeLE_zero_iff _).mpr fun _ => rfl).mono (Nat.zero_le d)

/-- The XOR of two functions of degree at most `d` has degree at most `d`. -/
theorem HasXorDegreeLE.xor {f g : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (hg : HasXorDegreeLE d g) : HasXorDegreeLE d (fun x => f x ^^^ g x) := by
  induction d generalizing f g with
  | zero =>
    rw [hasXorDegreeLE_zero_iff] at hf hg ⊢
    intro x
    rw [hf x, hg x]
  | succ d ih =>
    rw [hasXorDegreeLE_succ_iff] at hf hg ⊢
    intro a
    rw [show Masking.xorDeriv a (fun x => f x ^^^ g x) =
      fun x => Masking.xorDeriv a f x ^^^ Masking.xorDeriv a g x from funext (xorDeriv_xor a f g)]
    exact ih (hf a) (hg a)

/-- The product rule for the XOR-derivative. -/
theorem xorDeriv_and (a : BitVec k) (f g : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (fun y => f y &&& g y) x =
      (xorDeriv a f x &&& xorDeriv a g x) ^^^
        ((xorDeriv a f x &&& g x) ^^^ (f x &&& xorDeriv a g x)) := by
  unfold xorDeriv
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases (f (x ^^^ a))[i] <;> cases (g (x ^^^ a))[i] <;> cases (f x)[i] <;> cases (g x)[i] <;> rfl

/-- The AND of a function of degree at most `d` and a function of degree at most `e` has degree
at most `d + e`. -/
theorem HasXorDegreeLE.and {f g : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (hg : HasXorDegreeLE e g) : HasXorDegreeLE (d + e) (fun x => f x &&& g x) := by
  obtain ⟨s, hs⟩ : ∃ s, s = d + e := ⟨_, rfl⟩
  induction s generalizing d e f g with
  | zero =>
    obtain ⟨rfl, rfl⟩ : d = 0 ∧ e = 0 := by omega
    rw [Nat.add_zero, hasXorDegreeLE_zero_iff] at *
    intro x
    rw [hf x, hg x]
  | succ s ih =>
    rw [← hs, hasXorDegreeLE_succ_iff]
    intro a
    rw [show Masking.xorDeriv a (fun x => f x &&& g x) = _ from funext (xorDeriv_and a f g)]
    -- The derivative of a function of degree zero is zero.
    have zero {h : BitVec k → BitVec m} (hh : HasXorDegreeLE 0 h) (x : BitVec k) :
        Masking.xorDeriv a h x = 0 := by
      rw [hasXorDegreeLE_zero_iff] at hh
      simp [Masking.xorDeriv, hh (x ^^^ a), hh x]
    cases d with
    | zero =>
      cases e with
      | zero => omega
      | succ e =>
        simp only [zero hf, BitVec.ofNat_eq_ofNat, BitVec.zero_and, BitVec.zero_xor]
        exact (ih hf (hg.xorDeriv a) (by omega)).mono (by omega)
    | succ d =>
      cases e with
      | zero =>
        simp only [zero hg, BitVec.ofNat_eq_ofNat, BitVec.and_zero, BitVec.zero_xor,
          BitVec.xor_zero]
        exact (ih (hf.xorDeriv a) hg (by omega)).mono (by omega)
      | succ e =>
        refine .xor ?_ (.xor ?_ ?_)
        · exact (ih (hf.xorDeriv a) ((hg.xorDeriv a).mono (Nat.le_succ e)) (by omega)).mono
            (by omega)
        · exact (ih (hf.xorDeriv a) hg (by omega)).mono (by omega)
        · exact (ih hf (hg.xorDeriv a) (by omega)).mono (by omega)

/-- A composition with an XOR-affine map does not increase the degree. -/
theorem HasXorDegreeLE.comp_affine {f : BitVec k → BitVec m} {φ : BitVec l → BitVec k}
    (hf : HasXorDegreeLE d f) (hφ : IsXorAffine φ) : HasXorDegreeLE d (fun x => f (φ x)) := by
  induction d generalizing f with
  | zero =>
    rw [hasXorDegreeLE_zero_iff] at hf ⊢
    intro x
    rw [hf (φ x), hf (φ 0)]
  | succ d ih =>
    rw [hasXorDegreeLE_succ_iff] at hf ⊢
    intro a
    have e : Masking.xorDeriv a (fun x => f (φ x)) =
        fun x => Masking.xorDeriv (φ a ^^^ φ 0) f (φ x) := by
      funext x
      simp only [Masking.xorDeriv, hφ x a, BitVec.xor_assoc]
    rw [e]
    exact ih (hf _)

/-- A composition with an XOR-linear map on the output side does not increase the degree. -/
theorem HasXorDegreeLE.linear_comp {f : BitVec k → BitVec m} {ψ : BitVec m → BitVec l}
    (hf : HasXorDegreeLE d f) (hψ : IsXorLinear ψ) : HasXorDegreeLE d (fun x => ψ (f x)) := by
  induction d generalizing f with
  | zero =>
    rw [hasXorDegreeLE_zero_iff] at hf ⊢
    intro x
    rw [hf x]
  | succ d ih =>
    rw [hasXorDegreeLE_succ_iff] at hf ⊢
    intro a
    have e : Masking.xorDeriv a (fun x => ψ (f x)) = fun x => ψ (Masking.xorDeriv a f x) := by
      funext x
      exact (hψ _ _).symm
    rw [e]
    exact ih (hf a)

/-! ### Boolean functions of a tuple of bits -/

/-- A Boolean function of `n` bits as a function on bit vectors.
Input bit `i` is bit `i` of the vector. The result has the width one. -/
def bitFn (f : (Fin n → Bool) → Bool) : BitVec n → BitVec 1 :=
  fun v => BitVec.ofBool (f fun i => v[i])

/-- `bitFn` maps a XOR to a XOR. -/
theorem bitFn_xor (f g : (Fin n → Bool) → Bool) :
    bitFn (fun x => f x ^^ g x) = fun v => bitFn f v ^^^ bitFn g v := by
  funext v
  exact (BitVec.ofBool_xor_ofBool).symm

/-- `bitFn` maps an AND to an AND. -/
theorem bitFn_and (f g : (Fin n → Bool) → Bool) :
    bitFn (fun x => f x && g x) = fun v => bitFn f v &&& bitFn g v := by
  funext v
  exact (BitVec.ofBool_and_ofBool).symm

/-- Each input bit is a function of degree at most one. -/
theorem hasXorDegreeLE_bitFn_input (i : Fin n) : HasXorDegreeLE 1 (bitFn fun x => x i) := by
  rw [← isXorAffine_iff_hasXorDegreeLE_one]
  apply IsXorLinear.isXorAffine
  intro a b
  simp [bitFn]

/-- A vector function has degree at most `d` exactly when every output bit has degree at most `d`.
The output bits can have different degrees. -/
theorem hasXorDegreeLE_iff_bits (f : BitVec k → BitVec m) :
    HasXorDegreeLE d f ↔
      ∀ i : Fin m, HasXorDegreeLE d (fun x => BitVec.ofBool (f x)[i]) := by
  constructor
  · intro h i
    refine h.linear_comp (ψ := fun y => BitVec.ofBool y[i]) fun a b => ?_
    simp
  · intro h as ha x
    ext i hi
    have deriv (g : BitVec k → BitVec m) :
        xorDerivs as (fun x => BitVec.ofBool (g x)[i]) x =
          BitVec.ofBool (xorDerivs as g x)[i] := by
      clear ha
      induction as generalizing x with
      | nil => rfl
      | cons a as ih =>
        change xorDerivs as _ (x ^^^ a) ^^^ xorDerivs as _ x =
          BitVec.ofBool (xorDerivs as g (x ^^^ a) ^^^ xorDerivs as g x)[i]
        rw [ih, ih]
        simp
    have e := (deriv f).symm.trans (h ⟨i, hi⟩ as ha x)
    simpa using congrArg (fun y : BitVec 1 => y[0]) e

/-! ### The degree bound -/

/-- The number of AND gates of a bit-level program.
AND is the only gate of the basis that is not affine over `GF(2)`. -/
def andGates {g : ℕ} (p : Program boolSignature n g) : ℕ :=
  countOps p fun op => !op.IsXorAffine

/-- The number of AND gates of a masked circuit is the number of AND gates of its program. -/
theorem MaskedCircuit.andCount_eq_andGates {ι κ : Type*} {nI nO : ℕ}
    (c : MaskedCircuit boolSignature ι κ nI nO) : c.andCount = andGates c.program := rfl

/-- The empty program has no AND gate. -/
@[simp]
theorem andGates_empty : andGates (.empty : Program boolSignature n 0) = 0 := rfl

/-- One more gate adds one to the number of AND gates if it is an AND gate. -/
theorem andGates_gate {g : ℕ} (p : Program boolSignature n g) (line : Line boolSignature n g) :
    andGates (p.gate line) = andGates p + if line.op.IsXorAffine then 0 else 1 := by
  unfold andGates
  rw [countOps_gate]
  cases line.op.IsXorAffine <;> rfl

/-- A product of wires of a program with one more gate is a product of old wires, or it is a
product of the last wire and of old wires. In the second case one old wire less is necessary. -/
private theorem prod_wires_cases {g : ℕ} (L : List (Wire n (g + 1))) :
    ∃ L₀ : List (Wire n g),
      (L₀.length ≤ L.length ∧
        ∀ v : Wire n (g + 1) → Bool, L.all v = L₀.all fun w => v w.castSucc) ∨
      (L₀.length + 1 ≤ L.length ∧
        ∀ v : Wire n (g + 1) → Bool,
          L.all v = (v (.gate (Fin.last g)) && L₀.all fun w => v w.castSucc)) := by
  induction L with
  | nil => exact ⟨[], .inl ⟨le_rfl, fun _ => rfl⟩⟩
  | cons w L ih =>
    obtain ⟨L₀, h⟩ := ih
    cases w using Wire.lastCases with
    | last =>
      refine ⟨L₀, .inr ?_⟩
      rcases h with ⟨hl, h⟩ | ⟨hl, h⟩
      · exact ⟨Nat.succ_le_succ hl, fun v => by rw [List.all_cons, h]⟩
      · refine ⟨hl.trans (Nat.le_succ _), fun v => ?_⟩
        rw [List.all_cons, h, ← Bool.and_assoc, Bool.and_self]
    | castSucc w =>
      refine ⟨w :: L₀, ?_⟩
      rcases h with ⟨hl, h⟩ | ⟨hl, h⟩
      · exact .inl ⟨Nat.succ_le_succ hl, fun v => by rw [List.all_cons, h, List.all_cons]⟩
      · refine .inr ⟨Nat.succ_le_succ hl, fun v => ?_⟩
        rw [List.all_cons, h, List.all_cons, Bool.and_left_comm]

/-- In a program with `c` AND gates, a product of `m` wires has degree at most `m + c`. -/
theorem hasXorDegreeLE_prod_wires {g : ℕ} (p : Program boolSignature n g) (L : List (Wire n g)) :
    HasXorDegreeLE (L.length + andGates p) (bitFn fun x => L.all (p.trace boolInterp x)) := by
  induction p with
  | empty =>
    induction L with
    | nil => exact hasXorDegreeLE_const _ _
    | cons w L ih =>
      cases w with
      | gate j => exact j.elim0
      | input i =>
        simp only [List.all_cons, bitFn_and]
        exact ((hasXorDegreeLE_bitFn_input i).and ih).mono (by simp; omega)
  | @gate g p line ih =>
    obtain ⟨L₀, ⟨hl, h⟩ | ⟨hl, h⟩⟩ := prod_wires_cases L
    · simp only [h, Program.trace_gate_castSucc]
      refine (ih L₀).mono (Nat.add_le_add hl ?_)
      rw [andGates_gate]
      exact Nat.le_add_right _ _
    · simp only [h, Program.trace_gate_castSucc]
      have last (x : Fin n → Bool) : (p.gate line).trace boolInterp x (.gate (Fin.last g)) =
          boolInterp line.op fun i => p.trace boolInterp x (line.wires i) :=
        Program.eval_gate_last p line boolInterp x
      simp only [last]
      rw [andGates_gate]
      obtain ⟨op, wires⟩ := line
      -- One more factor in the product.
      have cons (w : Wire n g) := (ih (w :: L₀)).mono
        (show (w :: L₀).length + andGates p ≤ L.length + andGates p by simpa using hl)
      have old := (ih L₀).mono (show L₀.length + andGates p ≤ L.length + andGates p by omega)
      cases op with
      | const b =>
        cases b with
        | false => exact hasXorDegreeLE_const _ _
        | true => simpa [boolInterp, BoolOp.IsXorAffine] using old
      | not =>
        have e (x : Fin n → Bool) :
            (boolInterp .not (fun i => p.trace boolInterp x (wires i)) &&
              L₀.all (p.trace boolInterp x)) =
            (L₀.all (p.trace boolInterp x) ^^ (wires 0 :: L₀).all (p.trace boolInterp x)) := by
          simp only [boolInterp, List.all_cons]
          cases p.trace boolInterp x (wires 0) <;> simp
        simp only [e, bitFn_xor]
        exact old.xor (cons _)
      | xor =>
        have e (x : Fin n → Bool) :
            (boolInterp .xor (fun i => p.trace boolInterp x (wires i)) &&
              L₀.all (p.trace boolInterp x)) =
            ((wires 0 :: L₀).all (p.trace boolInterp x) ^^
              (wires 1 :: L₀).all (p.trace boolInterp x)) := by
          simp only [boolInterp, List.all_cons]
          exact Bool.and_xor_distrib_right _ _ _
        simp only [e, bitFn_xor]
        exact (cons _).xor (cons _)
      | and =>
        have e (x : Fin n → Bool) :
            (boolInterp .and (fun i => p.trace boolInterp x (wires i)) &&
              L₀.all (p.trace boolInterp x)) =
            (wires 0 :: wires 1 :: L₀).all (p.trace boolInterp x) := by
          simp only [boolInterp, List.all_cons, Bool.and_assoc]
        simp only [e]
        refine (ih _).mono ?_
        simp [BoolOp.IsXorAffine]
        omega

/-- **The degree bound.** In a program with `c` AND gates, each wire computes a Boolean function
of algebraic degree at most `c + 1` in the input bits. -/
theorem hasXorDegreeLE_wire {g : ℕ} (p : Program boolSignature n g) (w : Wire n g) :
    HasXorDegreeLE (andGates p + 1) (bitFn fun x => p.trace boolInterp x w) := by
  have h := hasXorDegreeLE_prod_wires p [w]
  simpa [Nat.add_comm] using h

/-- The contrapositive form: if a wire computes a function that does not have degree at most `d`,
then the program has at least `d` AND gates. -/
theorem le_andGates_of_not_hasXorDegreeLE {g : ℕ} (p : Program boolSignature n g) (w : Wire n g)
    (h : ¬ HasXorDegreeLE d (bitFn fun x => p.trace boolInterp x w)) : d ≤ andGates p := by
  by_contra hd
  exact h ((hasXorDegreeLE_wire p w).mono (by omega))

/-- A Boolean function with `n` input bits and `m` output bits as a function on bit vectors. -/
def wordFn (F : (Fin n → Bool) → Fin m → Bool) : BitVec n → BitVec m :=
  fun v => BitVec.ofFnLE (F fun i => v[i])

/-- Output bit `j` of `wordFn F` is output bit `j` of `F`. -/
@[simp]
theorem ofBool_getElem_wordFn (F : (Fin n → Bool) → Fin m → Bool) (v : BitVec n) (j : Fin m) :
    BitVec.ofBool (wordFn F v)[j] = bitFn (fun x => F x j) v := by
  simp [wordFn, bitFn]

/-- The degree bound for a circuit with some output bits: a circuit with `c` AND gates computes
a function of degree at most `c + 1`. -/
theorem hasXorDegreeLE_of_computes {C : Circuit boolSignature n m}
    {F : (Fin n → Bool) → Fin m → Bool} (h : C.Computes boolInterp F) :
    HasXorDegreeLE (andGates C.program + 1) (wordFn F) := by
  rw [hasXorDegreeLE_iff_bits]
  intro j
  simp only [ofBool_getElem_wordFn, ← h _]
  exact hasXorDegreeLE_wire C.program (C.outputs j)

end Masking
