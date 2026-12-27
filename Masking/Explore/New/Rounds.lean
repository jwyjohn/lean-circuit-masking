/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Reuse
import Mathlib.Tactic.FinCases

/-!
# Public addition and XOR on Boolean shares with a single common word

Each round converts to arithmetic shares, adds a public word to the first
share, converts back, and applies a public XOR to the first share.
The same auxiliary word serves every conversion in the list.
-/

@[expose] public section

namespace Masking
namespace GoubinRounds

open Cslib.Circuits

variable {k : ℕ}

/-- A unary gadget with two shares and a single random word. -/
abbrev Stage (k : ℕ) (W : Type) :=
  Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → BitVec k) W

/-- The B2A circuit with its random port type made explicit. -/
abbrev toArithmetic (k : ℕ) :
    Stage k (Option (Wire (goubinB2A k).inputCount (goubinB2A k).size)) :=
  (goubinB2A k).toGadget (wordInterp k)

/-- The A2B circuit with its random port type made explicit. -/
abbrev toBoolean (k : ℕ) :
    Stage k (Option (Wire (goubinA2B k).inputCount (goubinA2B k).size)) :=
  (goubinA2B k).toGadget (wordInterp k)

/-- Apply a public constant to the first share. The two inputs, the constant
and the result are all wires. -/
def translate (op : BitVec k → BitVec k → BitVec k) (c : BitVec k) : Stage k (Fin 4) where
  wire i x _ := ![x 0 0, x 0 1, c, op (x 0 0) c] i
  out _ j := ![(3 : Fin 4), 1] j

/-- A round keeps all wires of both conversions and both public operations. -/
abbrev RoundWire (k : ℕ) :=
  Option (Wire (goubinB2A k).inputCount (goubinB2A k).size) ⊕
    (Fin 4 ⊕ (Option (Wire (goubinA2B k).inputCount (goubinA2B k).size) ⊕ Fin 4))

/-- One round on two Boolean shares with a shared auxiliary word. -/
def round (c d : BitVec k) : Stage k (RoundWire k) :=
  (((translate (· ^^^ ·) d).compShared (toBoolean k)).compShared
    (translate (· + ·) c)).compShared (toArithmetic k)

/-- The wires of a list of rounds, including the final pair of shares. -/
def Wires (k : ℕ) : ℕ → Type
  | 0 => Fin 2
  | n + 1 => RoundWire k ⊕ Wires k n

/-- A list of rounds uses the same random word throughout. -/
def chain (k : ℕ) : (ps : List (BitVec k × BitVec k)) → Stage k (Wires k ps.length)
  | [] => { wire i x _ := x 0 i, out _ j := j }
  | (c,d) :: ps => (chain k ps).compShared (round c d)

/-- Evaluate the public additions and XORs from left to right. -/
def eval (ps : List (BitVec k × BitVec k)) (s : BitVec k) : BitVec k :=
  ps.foldl (fun a p => (a + p.1) ^^^ p.2) s

private abbrev Input (k : ℕ) := Fin 1 → Fin 2 → BitVec k
private abbrev Coins (k : ℕ) := Fin 1 → BitVec k

private theorem b2a (x : Input k) (r : Coins k) :
    (toArithmetic k).output x r = fun _ => ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1] := by
  funext i
  rw [Subsingleton.elim i 0]
  exact goubinB2A_output k x r

private theorem a2b (x : Input k) (r : Coins k) :
    (toBoolean k).output x r = fun _ => ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  funext i
  rw [Subsingleton.elim i 0]
  exact goubinA2B_output k x r

private theorem translated (op : BitVec k → BitVec k → BitVec k)
    (c : BitVec k) (x : Input k) (r : Coins k) :
    (translate op c).output x r = fun _ => ![op (x 0 0) c, x 0 1] := by
  funext i j
  fin_cases j <;> rfl

/-- One round keeps the second share and transforms the Boolean secret. -/
theorem round_output (c d : BitVec k) (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 1 → BitVec k) :
    (round c d).output x r = fun _ => ![(((x 0 0 ^^^ x 0 1) + c) ^^^ d) ^^^ x 0 1, x 0 1] := by
  unfold round
  simp only [Gadget.output_compShared, translated, a2b, b2a, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [add_right_comm, sub_add_cancel, BitVec.xor_assoc, BitVec.xor_comm (x 0 1),
    ← BitVec.xor_assoc]

private theorem translateNI (op : BitVec k → BitVec k → BitVec k) (c : BitVec k) :
    IsNI (translate op c) 1 := by
  apply isNI_of_share_local
  intro i
  let j : Fin 2 := if i = 1 then 1 else 0
  refine ⟨fun _ => {j}, by simp, fun x y h r => ?_⟩
  have he := h 0 j (by simp)
  unfold j at he
  fin_cases i
  · exact he
  · exact he
  · rfl
  · exact congrArg (fun a => op a c) he

private theorem addLaw (c : BitVec k) :
    UniformOnSharings (translate (· + ·) c) (addEncoding 2 (BitVec k))
      (addEncoding 2 (BitVec k)) (· + c) := by
  have hi : Implements (translate (· + ·) c) (addEncoding 2 (BitVec k))
      (addEncoding 2 (BitVec k)) (fun s i => s i + c) := by
    intro x r i
    rw [Subsingleton.elim i 0, translated]
    simp [addEncoding, Fin.sum_univ_two, add_right_comm]
  have h := (translateNI (· + ·) c).isProbingSecure (addEncoding_isPrivate 1 _)
  exact IsProbingSecure.uniform_output h hi (addEncoding_isSurjective 1 _) 0
    (fun s => ⟨fun _ => s - c, sub_add_cancel _ _⟩)

/-- The complete round is first-order probing secure with a common coin. -/
theorem round_isProbingSecure (c d : BitVec k) :
    IsProbingSecure (round c d) (xorEncoding 2 k) 1 := by
  have hx := xorEncoding_isSurjective 1 k
  have ha := addEncoding_isSurjective 1 (BitVec k)
  have h₁ := (translateNI (· ^^^ ·) d).isProbingSecure (xorEncoding_isPrivate 1 k)
  have h₂ : IsProbingSecure ((translate (· ^^^ ·) d).compShared (toBoolean k))
      (addEncoding 2 (BitVec k)) 1 :=
    h₁.compShared (G := toBoolean k) (goubinA2B_isProbingSecure k) (goubinA2B_uniform k)
      ha hx (fun x r t => (a2b x r).trans (a2b x t).symm)
  have h₃ := h₂.compShared
    ((translateNI (· + ·) c).isProbingSecure (addEncoding_isPrivate 1 _)) (addLaw c)
    ha ha (fun _ _ _ => rfl)
  exact h₃.compShared (G := toArithmetic k) (goubinB2A_isProbingSecure k) (goubinB2A_uniform k)
    hx ha (fun x r t => (b2a x r).trans (b2a x t).symm)

/-- Each round sends a uniform Boolean sharing to a uniform Boolean sharing. -/
theorem round_uniform (c d : BitVec k) :
    UniformOnSharings (round c d) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s => (s + c) ^^^ d) := by
  have hi : Implements (round c d) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s i => (s i + c) ^^^ d) := by
    intro x r i
    rw [Subsingleton.elim i 0, round_output]
    simp [xorEncoding, xorSum_two, BitVec.xor_assoc]
  exact IsProbingSecure.uniform_output (round_isProbingSecure c d) hi
    (xorEncoding_isSurjective 1 k) 0 (fun s =>
      ⟨fun _ => (s ^^^ d) - c, by simp [BitVec.xor_assoc]⟩)

/-- The list of rounds keeps the second share for every sample. -/
theorem chain_output (ps : List (BitVec k × BitVec k)) (x : Fin 1 → Fin 2 → BitVec k)
    (r : Fin 1 → BitVec k) :
    (chain k ps).output x r =
      fun _ => ![eval ps (x 0 0 ^^^ x 0 1) ^^^ x 0 1, x 0 1] := by
  induction ps generalizing x with
  | nil =>
    funext i j
    change x 0 j = _
    fin_cases j <;> simp [eval, BitVec.xor_assoc]
  | cons p ps ih =>
    obtain ⟨c, d⟩ := p
    change (chain k ps).output ((round c d).output x r) r = _
    rw [ih, round_output]
    simp [eval, BitVec.xor_assoc]

/-- The decoded output applies all the public operations in list order. -/
theorem chain_implements (ps : List (BitVec k × BitVec k)) :
    Implements (chain k ps) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s i => eval ps (s i)) := by
  intro x r i
  rw [Subsingleton.elim i 0, chain_output]
  simp [xorEncoding, xorSum_two, BitVec.xor_assoc]

/-- A single common random word suffices for first-order probing security
for any finite number of rounds on uniform Boolean input sharings. -/
theorem chain_isProbingSecure (ps : List (BitVec k × BitVec k)) :
    IsProbingSecure (chain k ps) (xorEncoding 2 k) 1 := by
  induction ps with
  | nil =>
    classical
    suffices IsNI (chain k []) 1 from this.isProbingSecure (xorEncoding_isPrivate 1 k)
    apply isNI_of_share_local
    intro i
    change Fin 2 at i
    exact ⟨fun _ => {i}, by simp, fun _ _ h _ => h 0 i (by simp)⟩
  | cons p ps ih =>
    obtain ⟨c, d⟩ := p
    have he := xorEncoding_isSurjective 1 k
    exact ih.compShared (round_isProbingSecure c d) (round_uniform c d) he he
      (fun x r t => (round_output c d x r).trans (round_output c d x t).symm)

/-- The complete chain gives uniform Boolean sharings of the computed secret. -/
theorem chain_uniform (ps : List (BitVec k × BitVec k)) :
    UniformOnSharings (chain k ps) (xorEncoding 2 k) (xorEncoding 2 k) (eval ps) := by
  have onto : Function.Surjective (eval ps) := by
    induction ps with
    | nil => exact Function.surjective_id
    | cons p ps ih =>
      intro s
      obtain ⟨z, hz⟩ := ih s
      refine ⟨(z ^^^ p.2) - p.1, ?_⟩
      simpa [eval, BitVec.xor_assoc] using hz
  exact IsProbingSecure.uniform_output (chain_isProbingSecure ps) (chain_implements ps)
    (xorEncoding_isSurjective 1 k) 0 (fun s => by
      obtain ⟨z, hz⟩ := onto s
      exact ⟨fun _ => z, hz⟩)

end GoubinRounds
end Masking
