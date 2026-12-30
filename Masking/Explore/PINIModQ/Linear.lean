/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RailMux

/-!
# A linear two-share modular A2B with one random word

The word has room for the carry. Its high mask bit controls the
selection and the other bits mask both candidates. Each individual
output has an input-independent law.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv

namespace Rail

variable {k q n : ℕ} {c : Code k} {f g : Value k}

/-- Close a certified program at its two output wires. -/
def close (a : Pin c f) (b : Pin c g) : Rec.Circuit 2 k where
  inputCount := 3
  randCount := 1
  size := c.n
  program := c.prog
  src := stdSrc 1 2 1
  out := fun _ j => some (![a.w,b.w] j)

private theorem wire (a : Pin c f) (b : Pin c g) (w : Cslib.Circuits.Wire 3 c.n) :
    ((close a b).toGadget (wordInterp k)).wire (some w) =
      fun x r => c.prog.trace (wordInterp k) (vec x r) w := by
  funext x r
  have e : (close a b).inputVec x r = vec x r := by
    funext i
    exact (inputVec_eq_elim (close a b) x r i).trans
      (inputVec_eq_elim (goubinA2BOneRand k) x r i).symm
  exact congrArg (fun y => c.prog.trace (wordInterp k) y w) e

/-- Every single wire has a simulation, and the output wires need no input. -/
theorem close_sni (a : Pin c f) (b : Pin c g) (ha : Free f) (hb : Free g) :
    IsSNI ((close a b).toGadget (wordInterp k)) 1 := by
  apply isSNI_one_of_wire
  · rintro (_ | w)
    · exact ⟨fun _ => ∅,by simp,fun _ _ _ => SameDist.refl _⟩
    erw [wire a b w]
    exact c.safe w
  intro _ j
  have h {v : Value k} (p : Pin c v) (hf : Free v) :
      Free fun x r => c.prog.trace (wordInterp k) (vec x r) p.w := by
    simpa only [p.val] using hf
  change Simulatable (((close a b).toGadget (wordInterp k)).wire
    (some (![a.w,b.w] j))) _
  rw [wire]
  fin_cases j
  · exact h a ha
  · exact h b hb

/-- The circuit returns the values of its certified pins. -/
theorem close_val (a : Pin c f) (b : Pin c g) (x : Input k) (r : Words 1 k) :
    xorSum (((close a b).toGadget (wordInterp k)).output x r 0) = f x r ^^^ g x r := by
  rw [xorSum_two]
  have val (w : Cslib.Circuits.Wire 3 c.n) := congrFun (congrFun (wire a b w) x) r
  exact congrArg₂ (· ^^^ ·) ((val _).trans (a.val x r)) ((val _).trans (b.val x r))

/-- Close the program at the two low output words. -/
def Pair.circuit (a : Pair k q n) : Rec.Circuit 2 k := close a.first a.last

/-- Both low output words are independently simulatable without inputs. -/
theorem Pair.sni (a : Pair k q n) :
    IsSNI (a.circuit.toGadget (wordInterp k)) 1 :=
  close_sni _ _ (hidden _) (hidden _)

/-- The two shares reconstruct the low part of the conditional subtraction. -/
theorem Pair.raw (a : Pair k q n) (x : Input k) (r : Words 1 k) :
    xorSum ((a.circuit.toGadget (wordInterp k)).output x r 0) =
      cut (conditionalSub q (total x)) := by
  refine (close_val a.first a.last x r).trans ?_
  simp [hide,payload,pad,cut_xor,BitVec.xor_comm (cut (mask x r)),BitVec.xor_assoc]

/-- Range and correctness of the conditional subtraction justify clearing the high bit. -/
theorem Pair.correct (a : Pair k q n) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    CorrectA2BQ q (a.circuit.toGadget (wordInterp k)) := by
  intro x r hx
  have e := conditionalSub_add hq hk _ _ (hx 0) (hx 1)
  have lt : (conditionalSub q (total x)).toNat < q :=
    e.trans_lt (Nat.mod_lt _ hq)
  have hz : (conditionalSub q (total x)).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  refine (congrArg BitVec.toNat (a.raw x r)).trans ?_
  rw [cut_eq hz,Fin.sum_univ_two]
  exact e

end Rail

/-- A two-share residue conversion with one random word and linear gate count. -/
def linearA2BQ (k q : ℕ) : Rec.Circuit 2 k := (Rail.program k q).circuit

/-- Both output positions and all three input ports are present. -/
theorem linearA2BQ_valid (k q : ℕ) :
    (linearA2BQ k q).WellFormed ∧ (linearA2BQ k q).Complete :=
  ⟨fun _ _ => rfl,MaskedCircuit.complete_build 1 2 2 1 1 (goubinA2BOneRandBody k)⟩

/-- For `0 < q`, `2*q ≤ 2^k` and both input shares below `q`, the output
XOR gives the canonical residue on every tape. -/
theorem linearA2BQ_correct (k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    CorrectA2BQ q ((linearA2BQ k q).toGadget (wordInterp k)) :=
  (Rail.program k q).correct hq hk

/-- A single probe on an output is independent of both inputs. -/
theorem linearA2BQ_isSNI (k q : ℕ) :
    IsSNI ((linearA2BQ k q).toGadget (wordInterp k)) 1 :=
  (Rail.program k q).sni

/-- The two-share circuit satisfies PINI at every order on all words. -/
theorem linearA2BQ_isPINI (k q t : ℕ) :
    IsPINI ((linearA2BQ k q).toGadget (wordInterp k)) t :=
  (linearA2BQ_isSNI k q).isPINI_each_order t

/-- At positive width both conversions together cost ten gates per bit
and ten more gates. Input biasing and selection cost twenty-one gates. -/
theorem linearA2BQ_cost (k q : ℕ) (hk : 1 ≤ k) :
    (linearA2BQ k q).size = 10*k+31 ∧ (linearA2BQ k q).randCount = 1 := by
  refine ⟨(Rail.program k q).gates.trans ?_,rfl⟩
  rw [goubinA2BOneRand_size k hk]
  omega

end Masking.PINIModQ
