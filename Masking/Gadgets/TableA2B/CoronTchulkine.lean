/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Cost
public import Masking.Gadgets.TableA2B.Steps
public import Masking.Gadgets.KoggeStone.NonInterference
public import Masking.Gadgets.KoggeStone.OutputSharing

/-!
# The one-table version of the method of Coron and Tchulkine: the results

The circuit is `Masking.ctA2B c n`, for words with `n` chunks of `c` bits. It is Debraize's
corrected and improved one-table version of the method of Coron and Tchulkine, as presented by Van
Beirendonck, D'Anvers, and Verbauwhede (TCHES 2021), Algorithms 3 and 4.
The file `Masking.Gadgets.TableA2B.Circuit` gives the circuit and the parts of the source that were
read.

## Main statements

* `Masking.ctA2B_implements`: correctness for each chunk size and for each number of chunks.
* `Masking.ctA2B_outputSharing_isUniform`: a uniform arithmetic sharing of a secret gives a uniform
  Boolean sharing of the secret.
* `Masking.ctA2B_size`: the cost is `3 * 2 ^ c + 19 * n + 5` gates for `n ≥ 1`. A lookup counts as
  one gate. The circuit for zero chunks has `3 * 2 ^ c + 7` gates (`Masking.ctA2B_size_zero`).
* `Masking.ctA2B_weightedSize`: the cost is `3 * 2 ^ c + (18 + L) * n + 5` for `n ≥ 1` when a lookup
  has the price `L`.
* `Masking.ctA2B_isProbingSecure`: first-order probing security for each chunk size and for each
  number of chunks. The adversary can probe each table entry, each address, and each lookup value.
* `Masking.ctA2B_not_isNI`: the circuit is not non-interfering for two or more bits.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open BuildM (bind_eq)
open Tab (Has Good Safe Step valAt inp)
open Chunk (low rep)

/-- The complete program: outputs, cost, and the safety of all wires. -/
theorem Tab.run_ctBody (c n : ℕ) :
    ∃ o z, (ctA2BBody c n).run' = ([[o, 1]], z) ∧ z.size = 3 * 2 ^ c + 17 * n + 2 * (n - 1) + 7 ∧
      z.ok = true ∧ z.nextRand = 1 ∧ Good inp Safe z ∧ Has inp z o (fun p => p.1 ^^^ p.2.1) := by
  obtain ⟨z₀, e₀, h₀⟩ := Tab.run_rand (BuildState.empty (tableSignature (c * n) c) (1 * 2 + 1)) 2
  have g₀ := Tab.good_of_size_zero z₀ h₀.size
  obtain ⟨z₁, e₁, h₁, v₁⟩ := Tab.run_const (inp := inp) z₀ (lowMask (c * n) c)
  have g₁ := g₀.step h₁ (.free (fun _ _ => lowMask (c * n) c) fun _ => rfl) v₁
  obtain ⟨z₂, e₂, h₂, v₂⟩ := (Tab.has_w z₁).and v₁
  have g₂ := g₁.step h₂ (.free (fun _ w => low c w) fun _ => rfl) v₂
  obtain ⟨z₃, e₃, h₃, v₃⟩ := (Tab.has_w z₂).xor v₂
  have g₃ := g₂.step h₃ (.free (fun _ w => w ^^^ low c w) fun _ => rfl) v₃
  obtain ⟨ts, z₄, e₄, h₄, g₄, v₄⟩ := Tab.run_ctTable g₃ (Tab.has_w z₃) (v₂.mono h₃)
  obtain ⟨z₅, e₅, h₅, v₅⟩ := Tab.run_const (inp := inp) z₄ 0
  have g₅ := g₄.step h₅ (.free (fun _ _ => 0) fun _ => rfl) v₅
  have h₃₅ := (h₃.trans h₄).trans h₅
  obtain ⟨rr, z₆, e₆, h₆, g₆, v₆⟩ := Tab.run_tabRep c n g₅ (v₂.mono h₃₅) v₅ fun j =>
    ⟨.free (fun _ w => ((fun a : BitVec (c * n) => a <<< c + low c w)^[j] 0) <<< c) fun _ => rfl,
      .free (fun _ w => (fun a : BitVec (c * n) => a <<< c + low c w)^[j + 1] 0) fun _ => rfl⟩
  obtain ⟨Γ, z₇, e₇, h₇, g₇, v₇⟩ :=
    Tab.run_tabRep c (n - 1) g₆ (((v₃.mono h₄).mono h₅).mono h₆) (v₅.mono h₆) fun j =>
      ⟨.free (fun _ w => ((fun a : BitVec (c * n) => a <<< c + (w ^^^ low c w))^[j] 0) <<< c)
        fun _ => rfl,
        .free (fun _ w => (fun a : BitVec (c * n) => a <<< c + (w ^^^ low c w))^[j + 1] 0)
        fun _ => rfl⟩
  obtain ⟨z₈, e₈, h₈, v₈⟩ := (Tab.has_a z₇).sub (v₆.mono h₇)
  have g₈ := g₇.step h₈ (.share (fun a w => a - rep c (low c w) n) fun _ => rfl) v₈
  obtain ⟨z₉, e₉, h₉, v₉⟩ := v₈.sub (v₇.mono h₈)
  have g₉ := g₈.step h₉
    (.share (fun a w => a - rep c (low c w) n - rep c (w ^^^ low c w) (n - 1)) fun _ => rfl) v₉
  have h₅₉ := ((h₆.trans h₇).trans h₈).trans h₉
  have inv : Tab.CtInv z₉ ⟨1 * 2 + 1 + z₈.size, 1, 1 * 2 + 1 + z₄.size⟩ n 0 := by
    refine ⟨v₉.congr fun p => ?_, (Tab.has_b z₉).congr fun p => ?_, (v₅.mono h₅₉).congr fun p => ?_⟩
    · have h := Chunk.rep_add_rep c n p.2.2
      rw [Chunk.low_width, ← h, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      exact sub_sub (p.1 - p.2.1) _ _
    · rw [Nat.mul_zero, BitVec.ushiftRight_zero]
    · apply BitVec.eq_of_toNat_eq
      rw [Chunk.toNat_low, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
      rfl
  obtain ⟨q, z₁₀, e₁₀, h₁₀, g₁₀, v₁₀⟩ := Tab.run_ctLoop n 0 (Nat.add_zero n) g₉
    (((v₁.mono h₂).mono h₃₅).mono h₅₉) ((v₄.mono h₅).mono h₅₉) inv
  obtain ⟨z₁₁, e₁₁, h₁₁, v₁₁⟩ := v₁₀.B.xor ((((v₆.mono h₇).mono h₈).mono h₉).mono h₁₀)
  replace v₁₁ : Has inp z₁₁ _ (fun p => p.1 ^^^ p.2.1) := v₁₁.congr fun p => by
    change low (c * n) (Tab.masked c n p) ^^^ rep c (low c p.2.2) n = _
    rw [Chunk.low_width, Tab.masked, BitVec.xor_assoc, BitVec.xor_assoc,
      BitVec.xor_comm (rep c (low c p.2.2) n), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have g₁₁ := g₁₀.step h₁₁ (.boolean (fun u _ => u) (fun x _ => x) fun _ => rfl) v₁₁
  have h := ((((((h₀.trans h₁).trans h₂).trans h₃₅).trans h₅₉).trans h₁₀).trans h₁₁)
  refine ⟨_, z₁₁, ?_, ?_, h.ok, h.rand, g₁₁, v₁₁⟩
  · exact bind_eq e₀ <| bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <|
      bind_eq e₆ <| bind_eq e₇ <| bind_eq e₈ <| bind_eq e₉ <| bind_eq e₁₀ <| bind_eq e₁₁ rfl
  · have e := h.size
    rw [show (BuildState.empty (tableSignature (c * n) c) (1 * 2 + 1)).size = 0 from rfl] at e
    omega

/-- The builder finds no error. -/
theorem ctA2B_buildOk (c n : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (ctA2BBody c n) = true := by
  obtain ⟨o, z, e, _, ok, rand, _, ho⟩ := Tab.run_ctBody c n
  exact Tab.buildOk_two e ok rand ho.lt (Tab.has_b z).lt

/-- The cost for one or more chunks: `3 * 2 ^ c + 19 * n + 5` gates. A lookup counts as one gate. -/
theorem ctA2B_size (c n : ℕ) (hn : 1 ≤ n) : (ctA2B c n).size = 3 * 2 ^ c + 19 * n + 5 := by
  obtain ⟨o, z, e, h, _⟩ := Tab.run_ctBody c n
  refine (Tab.size_build e).trans (h.trans ?_)
  omega

/-- The cost for zero chunks. The formula of `Masking.ctA2B_size` does not apply. -/
theorem ctA2B_size_zero (c : ℕ) : (ctA2B c 0).size = 3 * 2 ^ c + 7 := by
  obtain ⟨o, z, e, h, _⟩ := Tab.run_ctBody c 0
  exact (Tab.size_build e).trans h

/-- The conversion uses one random word. -/
theorem ctA2B_randCount (c n : ℕ) : (ctA2B c n).randCount = 1 := rfl

/-- The conversion has one lookup for each chunk. -/
theorem ctA2B_lookupCount (c n : ℕ) : (ctA2B c n).countOps (fun op => op.isLookup) = n := by
  obtain ⟨o, z, e, _, ok, _⟩ := Tab.run_ctBody c n
  exact (Tab.opCount_ctBody c n).build (by rw [e]; exact ok)

/-- The cost for one or more chunks when a lookup has the price `L` and each other gate has the
price 1. The cost includes the computation of the table: `3 * 2 ^ c` gates. -/
theorem ctA2B_weightedSize (c n L : ℕ) (hn : 1 ≤ n) :
    (ctA2B c n).weightedSize (tableCost L) = 3 * 2 ^ c + (18 + L) * n + 5 := by
  have h := weightedSize_tableCost (ctA2B c n) (ctA2B_lookupCount c n) L
  rw [ctA2B_size c n hn] at h
  rw [Nat.add_mul]
  omega

/-- The value of the output shares. The random word has no effect on them. -/
theorem ctA2B_output (c n : ℕ) (x : Fin 1 → Fin 2 → BitVec (c * n))
    (ρ : Fin 1 → BitVec (c * n)) :
    ((ctA2B c n).toGadget (tableInterp (c * n) c)).output x ρ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  obtain ⟨o, z, e, _, _, _, _, ho⟩ := Tab.run_ctBody c n
  have hx : Word.inputs x ρ = inp (x 0 0 + x 0 1, x 0 1, ρ 0) := by
    refine congrArg₂ Word.inputs (funext fun i => ?_) (funext fun i => ?_)
    · rw [Subsingleton.elim i 0]
      funext j
      match j with
      | 0 => exact (add_sub_cancel_right (x 0 0) (x 0 1)).symm
      | 1 => rfl
    · rw [Subsingleton.elim i 0]
  refine (Tab.output_two e x ρ).trans ?_
  rw [hx, ho.val, (Tab.has_b z).val]

/-- Correctness: the conversion keeps the secret. -/
theorem ctA2B_implements (c n : ℕ) :
    Implements ((ctA2B c n).toGadget (tableInterp (c * n) c)) (addEncoding 2 (BitVec (c * n)))
      (xorEncoding 2 (c * n)) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, ctA2B_output c n x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- For each secret, a uniform arithmetic sharing of the secret and a uniform random word give a
uniform Boolean sharing of the secret. -/
theorem ctA2B_outputSharing_isUniform (c n : ℕ) (s : Fin 1 → BitVec (c * n)) :
    IsUniform ((ctA2B_implements c n).outputSharing s 0) :=
  isUniform_a2b_outputSharing (ctA2B_implements c n)
    (fun x ρ => congrFun (ctA2B_output c n x ρ) 1) s

/-- The one-table version of the method of Coron and Tchulkine is first-order probing secure, for
each chunk size `c` and for each number `n` of chunks. -/
theorem ctA2B_isProbingSecure (c n : ℕ) :
    IsProbingSecure ((ctA2B c n).toGadget (tableInterp (c * n) c))
      (addEncoding 2 (BitVec (c * n))) 1 := by
  apply Tab.isProbingSecure_of_good (ctA2BBody c n)
  obtain ⟨o, z, e, _, _, _, g, _⟩ := Tab.run_ctBody c n
  rw [e]
  exact g

/-- The conversion is not non-interfering for two or more bits: the first output share has the fixed
value `(A + R) ⊕ R`, and this value uses the two input shares. -/
theorem ctA2B_not_isNI (c n : ℕ) (h : 2 ≤ c * n) :
    ¬ IsNI ((ctA2B c n).toGadget (tableInterp (c * n) c)) 1 :=
  have : Nonempty (Fin (ctA2B c n).randCount → BitVec (c * n)) := ⟨fun _ => 0⟩
  not_isNI_one_of_a2b_output _ h fun x ρ => congrFun (ctA2B_output c n x ρ) 0

end Masking
