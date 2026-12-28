/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Reuse
public import Cslib.Computability.Circuit.Composition
import Mathlib.Tactic.FinCases

/-!
# Public addition and XOR on Boolean shares with a single common word

Each round converts to arithmetic shares, adds a public word to the first
share, converts back, and applies a public XOR to the first share.
The same auxiliary word serves every conversion in the list.
The compiled circuit passes this word through the third port of every
block. The empty list uses only the two input shares.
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
  exact h.uniform_on_sharings hi (addEncoding_isSurjective 1 _)
    (fun s => ⟨s - c, sub_add_cancel _ _⟩)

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
  exact (round_isProbingSecure c d).uniform_on_sharings hi (xorEncoding_isSurjective 1 k)
    (fun s => ⟨(s ^^^ d) - c, by simp [BitVec.xor_assoc]⟩)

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
  exact (chain_isProbingSecure ps).uniform_on_sharings (chain_implements ps)
    (xorEncoding_isSurjective 1 k) onto

/-! ### Compilation with one common random input -/

/-- A circuit block on two shares and one coin. -/
abbrev Block (k : ℕ) := Circuit (wordSignature k) 3 3

/-- Keep the two designated shares and forward the original coin wire. -/
def conversion (body : BuildM (wordSignature k) 3 (List (List WireId)))
    (ok : MaskedCircuit.buildOk 1 2 2 1 1 body = true) :
    Block k :=
  let c := MaskedCircuit.build 1 2 2 1 1 body
  let wf := MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 body ok
  ⟨c.program, ![(c.out 0 0).get (wf 0 0), (c.out 0 1).get (wf 0 1), .input 2]⟩

/-- Emit a public constant and a gate. Replace the first share by its result. -/
def publicOp (c : BitVec k) (line : Line (wordSignature k) 3 1) : Block k :=
  ⟨.gate (.gate .empty ⟨.const c, Fin.elim0⟩) line, ![.gate 1, .input 1, .input 2]⟩

/-- Pass the same coin wire through both conversions and both public operations. -/
def roundBlock (c d : BitVec k) : Block k :=
  let b := conversion (goubinB2ABody k) (goubinB2A_buildOk k)
  let a := conversion (goubinA2BBody k) (goubinA2B_buildOk k)
  let add := publicOp c ⟨.add, ![.input 0, .gate 0]⟩
  let xor := publicOp d ⟨.xor, ![.input 0, .gate 0]⟩
  ((xor.comp a).comp add).comp b

/-- Compose the round programs in list order. -/
def blocks : List (BitVec k × BitVec k) → Block k
  | [] => Circuit.id _ 3
  | (c,d) :: ps => (blocks ps).comp (roundBlock c d)

/-- Compile the list to a single word circuit. Each conversion reads the same
random input. The empty circuit passes through the shares and uses no coins. -/
def circuit : List (BitVec k × BitVec k) →
    MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2
  | [] => MaskedCircuit.build 1 2 2 1 0 (pure [[0,1]])
  | p :: ps =>
    let b := blocks (p :: ps)
    { inputCount := 3, randCount := 1, size := b.size, program := b.program
      src := stdSrc 1 2 1, out := fun _ j => some (b.outputs j.castSucc) }

-- The correspondence fixes a semantic wire before the input and coin are chosen.
private structure Realizes {W : Type} (b : Block k) (G : Stage k W) : Prop where
  output : ∀ (x : Input k) (r : Coins k),
    b.eval (wordInterp k) (Word.inputs x r) = Word.inputs (G.output x r) r
  gate : ∀ j : Fin b.size, ∃ w : W, ∀ (x : Input k) (r : Coins k),
    b.program.trace (wordInterp k) (Word.inputs x r) (.gate j) = G.wire w x r

private theorem Realizes.comp {W U : Type} {p q : Block k} {G : Stage k W} {H : Stage k U}
    (hq : Realizes q H) (hp : Realizes p G) :
    Realizes (q.comp p) (H.compShared G) := by
  constructor
  · intro x r
    rw [Circuit.eval_comp, hp.output, hq.output, Gadget.output_compShared]
  · intro j
    change Fin (p.size + q.size) at j
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨w, hw⟩ := hp.gate j
      refine ⟨.inl w, fun x r => ?_⟩
      exact (Program.trace_append_castAdd p.program p.outputs (wordInterp k)
        (Word.inputs x r) q.program (.gate j)).trans (hw x r)
    | right j =>
      obtain ⟨w, hw⟩ := hq.gate j
      refine ⟨.inr w, fun x r => ?_⟩
      refine (Program.trace_append_appendedWire p.program p.outputs (wordInterp k)
        (Word.inputs x r) q.program (.gate j)).trans ?_
      change q.program.trace _ (p.eval _ _) _ = H.wire w (G.output x r) r
      rw [hp.output, hw]

private theorem conversion_realizes (body : BuildM (wordSignature k) 3 (List (List WireId)))
    (ok : MaskedCircuit.buildOk 1 2 2 1 1 body = true) :
    Realizes (conversion body ok)
      ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) := by
  let c := MaskedCircuit.build 1 2 2 1 1 body
  have layout (x : Input k) (r : Coins k) : Word.inputs x r = c.inputVec x r := by
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  constructor
  · intro x r
    rw [layout]
    have wf := MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 body ok
    have read (j : Fin 2) := congrArg (fun w => (c.toGadget (wordInterp k)).wire w x r)
      (Option.some_get (wf 0 j))
    funext i
    change Fin 3 at i
    fin_cases i
    · exact read 0
    · exact read 1
    · rfl
  · intro j
    refine ⟨some (.gate j), fun x r => ?_⟩
    rw [layout]
    rfl

private theorem publicOp_realizes (c : BitVec k) (line : Line (wordSignature k) 3 1)
    (op : BitVec k → BitVec k → BitVec k)
    (h : ∀ (x : Input k) (r : Coins k),
      (publicOp c line).program.trace (wordInterp k) (Word.inputs x r) (.gate (1 : Fin 2)) =
        op (x 0 0) c) :
    Realizes (publicOp c line) (translate op c) := by
  constructor
  · intro x r
    funext i
    fin_cases i
    · exact h x r
    · rfl
    · rfl
  · intro j
    change Fin 2 at j
    fin_cases j
    · exact ⟨2, fun _ _ => rfl⟩
    · exact ⟨3, h⟩

private theorem roundBlock_realizes (c d : BitVec k) :
    Realizes (roundBlock c d) (round c d) := by
  have hx := publicOp_realizes d ⟨.xor, ![.input 0, .gate 0]⟩ (· ^^^ ·) (fun _ _ => rfl)
  have ha := publicOp_realizes c ⟨.add, ![.input 0, .gate 0]⟩ (· + ·) (fun _ _ => rfl)
  exact ((hx.comp (conversion_realizes _ (goubinA2B_buildOk k))).comp ha).comp
    (conversion_realizes _ (goubinB2A_buildOk k))

private theorem blocks_realize (ps : List (BitVec k × BitVec k)) :
    Realizes (blocks ps) (chain k ps) := by
  induction ps with
  | nil =>
    refine ⟨?_, fun j => Fin.elim0 j⟩
    intro x r
    funext i
    fin_cases i <;> rfl
  | cons p ps ih =>
    obtain ⟨c, d⟩ := p
    exact ih.comp (roundBlock_realizes c d)

private theorem circuit_layout (p : BitVec k × BitVec k) (ps : List (BitVec k × BitVec k))
    (x : Input k) (r : Coins k) :
    (circuit (p :: ps)).inputVec x (fun _ => r 0) = Word.inputs x r := by
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

/-- For each common word, the compiled circuit returns exactly the shares of
the semantic chain. The empty circuit has no port to receive the word. -/
theorem circuit_output (ps : List (BitVec k × BitVec k)) (x : Fin 1 → Fin 2 → BitVec k)
    (r : Fin 1 → BitVec k) :
    ((circuit ps).toGadget (wordInterp k)).output x (fun _ => r 0) = (chain k ps).output x r := by
  funext i j
  rw [Subsingleton.elim i 0]
  cases ps with
  | nil => fin_cases j <;> rfl
  | cons p ps =>
    change (blocks (p :: ps)).eval (wordInterp k)
      ((circuit (p :: ps)).inputVec x (fun _ => r 0)) j.castSucc = _
    rw [circuit_layout, (blocks_realize _).output]
    fin_cases j <;> rfl

/-- Every input or gate of the compiled program has the value of a fixed wire
of the semantic chain for all input shares and all common words. -/
theorem circuit_wire (ps : List (BitVec k × BitVec k))
    (w : Wire (circuit ps).inputCount (circuit ps).size) :
    ∃ v : Wires k ps.length, ∀ x (r : Fin 1 → BitVec k),
      ((circuit ps).toGadget (wordInterp k)).wire (some w) x (fun _ => r 0) =
        (chain k ps).wire v x r := by
  cases ps with
  | nil =>
    cases w with
    | input i =>
      change Fin 2 at i
      refine ⟨i, fun x r => ?_⟩
      fin_cases i <;> rfl
    | gate j => exact Fin.elim0 j
  | cons p ps =>
    obtain ⟨c,d⟩ := p
    cases w with
    | input i =>
      change Fin 3 at i
      refine ⟨.inl (.inl (some (.input i))), fun x r => ?_⟩
      fin_cases i <;> rfl
    | gate j =>
      obtain ⟨v, hv⟩ := (blocks_realize ((c,d) :: ps)).gate j
      refine ⟨v, fun x r => ?_⟩
      rw [MaskedCircuit.toGadget_wire_some, circuit_layout]
      exact hv x r

/-- Each output of the compiled circuit designates a program wire. -/
theorem circuit_wellFormed (ps : List (BitVec k × BitVec k)) : (circuit ps).WellFormed := by
  intro i j
  rw [Subsingleton.elim i 0]
  cases ps with
  | nil => fin_cases j <;> rfl
  | cons => rfl

/-- The standard layout includes every input share and every allocated coin. -/
theorem circuit_complete (ps : List (BitVec k × BitVec k)) : (circuit ps).Complete := by
  have hs (n : ℕ) : Function.Surjective (stdSrc 1 2 n) := by
    rintro (p | q)
    · exact ⟨finSumFinEquiv (.inl (finProdFinEquiv p)), by simp [stdSrc]⟩
    · exact ⟨finSumFinEquiv (.inr q), by simp [stdSrc]⟩
  cases ps with
  | nil => exact hs 0
  | cons => exact hs 1

/-- A nonempty list needs one random input in this construction. An empty
list needs none. -/
theorem circuit_randCount (ps : List (BitVec k × BitVec k)) :
    (circuit ps).randCount = if ps.isEmpty then 0 else 1 := by
  cases ps <;> rfl

private theorem constCoin (r : Coins k) : (fun _ : Fin 1 => r 0) = r := by
  funext i
  rw [Subsingleton.elim i 0]

/-- The compiled circuit evaluates the public operations from left to right. -/
theorem circuit_implements (ps : List (BitVec k × BitVec k)) :
    Implements ((circuit ps).toGadget (wordInterp k)) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s i => eval ps (s i)) := by
  intro x r i
  obtain ⟨z, hz⟩ : ∃ z : Coins k, (fun _ : Fin (circuit ps).randCount => z 0) = r := by
    cases ps with
    | nil => exact ⟨fun _ => 0, funext fun j => Fin.elim0 j⟩
    | cons => exact ⟨r, constCoin r⟩
  rw [← hz, circuit_output]
  exact chain_implements ps x z i

/-- One word probe anywhere in the compiled circuit has a secret-independent
law when the Boolean input sharing is uniform. -/
theorem circuit_isProbingSecure (ps : List (BitVec k × BitVec k)) :
    IsProbingSecure ((circuit ps).toGadget (wordInterp k)) (xorEncoding 2 k) 1 := by
  cases ps with
  | nil =>
    apply IsNI.isProbingSecure _ (xorEncoding_isPrivate 1 k)
    apply isNI_of_share_local
    rintro (_ | (i | j))
    · exact ⟨fun _ => ∅, by simp, fun _ _ _ _ => rfl⟩
    · change Fin 2 at i
      refine ⟨fun _ => {i}, by simp, fun x y h r => ?_⟩
      have he := h 0 i (by simp)
      fin_cases i <;> exact he
    · exact Fin.elim0 j
  | cons p ps =>
    obtain ⟨c, d⟩ := p
    let qs := (c,d) :: ps
    apply isProbingSecure_one_of_wire
    intro w s t
    obtain ⟨v, hv⟩ : ∃ v : Wires k qs.length, ∀ x (r : Coins k),
        ((circuit qs).toGadget (wordInterp k)).wire w x r = (chain k qs).wire v x r := by
      cases w with
      | none => exact ⟨.inl (.inl none), fun _ _ => rfl⟩
      | some u =>
        obtain ⟨v, hv⟩ := circuit_wire qs u
        refine ⟨v, fun x r => ?_⟩
        exact (congrArg (((circuit qs).toGadget (wordInterp k)).wire (some u) x)
          (constCoin r).symm).trans (hv x r)
    have he := funext fun x => funext (hv x)
    unfold qs at he
    rw [he]
    exact (chain_isProbingSecure qs {v} (by simp) s t).comp (fun z => z ⟨v, by simp⟩)

private theorem a2b_size_zero : (goubinA2B 0).size = 10 := by decide +kernel

private theorem a2b_size (k : ℕ) : (goubinA2B k).size = 10 + 5 * (k - 1) := by
  cases k with
  | zero => exact a2b_size_zero
  | succ k => rw [goubinA2B_size (k + 1) (Nat.succ_pos k)]; omega

private theorem roundBlock_size (c d : BitVec k) :
    (roundBlock c d).size = 21 + 5 * (k - 1) := by
  calc
    _ = (goubinB2A k).size + (2 + ((goubinA2B k).size + 2)) := rfl
    _ = _ := by rw [goubinB2A_size, a2b_size]; omega

private theorem blocks_size (ps : List (BitVec k × BitVec k)) :
    (blocks ps).size = ps.length * (21 + 5 * (k - 1)) := by
  induction ps with
  | nil => rw [List.length_nil, zero_mul]; rfl
  | cons p ps ih =>
    obtain ⟨c,d⟩ := p
    rw [blocks, Circuit.size_comp, roundBlock_size, ih, List.length_cons,
      Nat.succ_mul ps.length, Nat.add_comm]

/-- Each round has seven B2A gates, ten fixed A2B gates, five gates per
carry iteration and four gates for the constants and public operations. -/
theorem circuit_size (ps : List (BitVec k × BitVec k)) :
    (circuit ps).size = ps.length * (21 + 5 * (k - 1)) := by
  cases ps with
  | nil => rw [List.length_nil, zero_mul]; rfl
  | cons p ps => exact blocks_size (p :: ps)

end GoubinRounds
end Masking
