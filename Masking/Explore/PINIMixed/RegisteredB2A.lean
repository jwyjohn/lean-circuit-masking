/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Registers

/-!
# A two-share glitch-robust Boolean to arithmetic conversion

The second word masks both arguments of the last XOR. Registers isolate these
arguments from their predecessors. Their joint value is a permutation of the tape
for each fixed pair of shares.
-/

@[expose] public section

namespace Masking.PINIMixed

namespace Registered

variable {k r : ℕ}

/-- Share 0 and the whole random tape. -/
def localX : Scope k r := fun u v => u.x = v.x ∧ u.ρ = v.ρ

/-- Share 1 and the whole random tape. -/
def localY : Scope k r := fun u v => u.y = v.y ∧ u.ρ = v.ρ

/-- A local cone uses the same tape on both sides. -/
theorem matchX : Matches (localX : Scope k r) 0 :=
  fun _ _ _ _ h => ⟨Equiv.refl _, fun _ => ⟨h,rfl⟩⟩

/-- The same tape works for a local cone of share 1. -/
theorem matchY : Matches (localY : Scope k r) 1 :=
  fun _ _ _ _ h => ⟨Equiv.refl _, fun _ => ⟨h,rfl⟩⟩

/-- A local cone of share 0 admits a coupling. -/
theorem safeX : Safe (localX : Scope k r) := ⟨0, matchX⟩

/-- A local cone of share 1 admits a coupling. -/
theorem safeY : Safe (localY : Scope k r) := ⟨1, matchY⟩

/-- An injective map from tapes to tuples of the same type gives a coupling
at any index. The map permutes the finite tape for each fixed input. -/
theorem matchTuple (F : Run k r → Fin r → BitVec k)
    (hinj : ∀ x y, Function.Injective (fun ρ => F ⟨x,y,ρ⟩)) (j : Fin 2) :
    Matches (fun u v => F u = F v) j := by
  let E (x y : BitVec k) := Equiv.ofBijective (fun ρ => F ⟨x,y,ρ⟩)
    (Finite.injective_iff_bijective.mp (hinj x y))
  intro x y x' y' _
  exact ⟨(E x y).trans (E x' y').symm, fun ρ => ((E x' y').apply_symm_apply (E x y ρ)).symm⟩

/-- Change just the first random word to couple two XOR masks. -/
theorem matchMask [NeZero r] (z : BitVec k → BitVec k → BitVec k) (j : Fin 2) :
    Matches (r := r) (k := k) (fun u v =>
      (if j = 0 then u.x = v.x else u.y = v.y) ∧
      z u.x u.y ^^^ u.ρ 0 = z v.x v.y ^^^ v.ρ 0 ∧ ∀ i, i ≠ 0 → u.ρ i = v.ρ i) j := by
  intro x y x' y' h
  let F (ρ : Fin r → BitVec k) (i : Fin r) :=
    if i = 0 then z x' y' ^^^ (z x y ^^^ ρ 0) else ρ i
  have inj : Function.Injective F := by
    intro a b e
    funext i
    by_cases hi : i = 0
    · simpa [F, hi, BitVec.xor_right_inj] using congrFun e i
    · simpa [F, hi] using congrFun e i
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj), fun ρ =>
    ⟨h, ?_, fun i hi => ?_⟩⟩
  · change _ = _ ^^^ F ρ 0
    simp [F, ← BitVec.xor_assoc]
  · exact (ite_eq_right hi).symm

namespace B2A

/-- First masked input, available after one register. -/
def masked : Val k 2 := fun u => u.x ^^^ u.ρ 0

/-- Agreement needed for the subtraction on the second branch. -/
def middle : Scope k 2 := fun u v =>
  u.y = v.y ∧ masked u = masked v ∧ ∀ i, i ≠ 0 → u.ρ i = v.ρ i

/-- The other branch uses share 1 and a uniform first masked input. -/
theorem safeMiddle : Safe (middle : Scope k 2) :=
  ⟨1, matchMask (fun x _ => x) 1⟩

/-- The two stable signals observed at the final XOR. -/
def pair (u : Run k 2) : Fin 2 → BitVec k :=
  ![((masked u ^^^ u.y) - u.y) ^^^ u.ρ 1, ((u.x - u.ρ 0) ^^^ masked u) ^^^ u.ρ 1]

/-- The arithmetic mask is the second input share refreshed with the first random word. -/
def mask : Val k 2 := fun u => u.y ^^^ u.ρ 0

/-- First output of the conversion. -/
def result : Val k 2 := fun u => (u.x ^^^ u.y) - mask u

/-- The extra mask cancels at the last gate. -/
theorem combine (u : Run k 2) : pair u 0 ^^^ pair u 1 = result u := by
  have h := goubinB2AFn_eq (masked u) (mask u) (u.ρ 0)
  have h₁ : u.ρ 0 ^^^ mask u = u.y := by
    simp [mask, BitVec.xor_comm u.y, ← BitVec.xor_assoc]
  have h₂ : masked u ^^^ u.ρ 0 = u.x := by simp [masked, BitVec.xor_assoc]
  have h₃ : masked u ^^^ mask u = u.x ^^^ u.y := by rw [masked, BitVec.xor_assoc, h₁]
  rw [goubinB2AFn, h₁, goubinPhi, goubinPhi, h₂, h₃] at h
  have cancel (a b z : BitVec k) : a ^^^ z ^^^ (b ^^^ z) = a ^^^ b := by
    rw [BitVec.xor_comm b, ← BitVec.xor_assoc, BitVec.xor_assoc a]
    simp
  exact (cancel _ _ (u.ρ 1)).trans h

/-- Couple the two registers at index 0. At fixed inputs their values determine the tape. -/
theorem matchPair : Matches (fun u v : Run k 2 => pair u = pair v) 0 := by
  apply matchTuple
  intro x y a b e
  have he := congrArg (fun p : Fin 2 → BitVec k => p 0 ^^^ p 1) e
  dsimp only at he
  rw [combine, combine] at he
  have h₀ : a 0 = b 0 := by simpa [result, mask, BitVec.xor_right_inj] using he
  have h₁ : a 1 = b 1 := by
    simpa [pair, masked, h₀, BitVec.xor_right_inj] using congrFun e 1
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Nine combinational gates and three registers. The branch with share 0 reads the
first XOR directly. The branch with share 1 reads its registered copy. -/
def design (k : ℕ) : Design k 2 12 3 2 result mask := by
  let p := start k 2 2
  let a := binary .xor safeX ((X p).see fun _ _ h => h.1)
    ((R p 0).see fun _ _ h => congrFun h.2 0)
  let ar := register a.last (by decide)
  let u := binary .sub safeX ((X ar.next).see fun _ _ h => h.1)
    ((R ar.next 0).see fun _ _ h => congrFun h.2 0)
  let t := binary .xor safeX u.last (u.keep (ar.keep a.last))
  let m := binary .xor safeX t.last ((R t.next 1).see fun _ _ h => congrFun h.2 1)
  let tr := register m.last (by decide)
  let z := tr.keep (m.keep (t.keep (u.keep ar.last)))
  let v := binary .xor safeMiddle (z.see fun _ _ h => h.2.1)
    ((Y tr.next).see fun _ _ h => h.1)
  let w := binary .sub safeMiddle v.last ((Y v.next).see fun _ _ h => h.1)
  let m' := binary .xor safeMiddle w.last ((R w.next 1).see fun _ _ h => h.2.2 1 (by decide))
  let wr := register m'.last (by decide)
  let z' := wr.keep (m'.keep (w.keep (v.keep tr.last)))
  let out := binary .xor (S := fun u v : Run k 2 => pair u = pair v) ⟨0,matchPair⟩
    (wr.last.see fun _ _ h => congrFun h 0) (z'.see fun _ _ h => congrFun h 1)
  let b := binary .xor safeY ((Y out.next).see fun _ _ h => h.1)
    ((R out.next 0).see fun _ _ h => congrFun h.2 0)
  exact ⟨b.next, _, localY, 0, b.keep (out.last.change combine rfl fun _ _ h => h),
    b.last, matchPair, matchY⟩

end B2A
end Registered

open Registered

/-- Two-share Boolean to arithmetic conversion with explicit register gates. -/
def robustB2A (k : ℕ) : RegConversion k := (B2A.design k).circuit

/-- The two output wires exist and all shares and tape words have input wires. -/
theorem robustB2A_valid (k : ℕ) : (robustB2A k).WellFormed ∧ (robustB2A k).Complete :=
  ⟨(B2A.design k).wellFormed, (B2A.design k).complete⟩

/-- The conversion works for every width, including zero. -/
theorem robustB2A_implements (k : ℕ) :
    Implements ((robustB2A k).toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s := by
  unfold robustB2A
  intro x ρ i
  change Fin 2 → BitVec k at ρ
  rw [Subsingleton.elim i 0, (B2A.design k).output]
  simp [B2A.result, addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two]

/-- All probes, including the input to each register, satisfy glitch-robust PINI. -/
theorem robustB2A_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((robustB2A k).toGadget (regInterp (wordInterp k))) (robustB2A k).glitchExt t :=
  (B2A.design k).secure t

/-- A single extended probe is independent of the Boolean secret. -/
theorem robustB2A_isRobustProbingSecure (k : ℕ) :
    IsRobustProbingSecure ((robustB2A k).toGadget (regInterp (wordInterp k)))
      (robustB2A k).glitchExt (xorEncoding 2 k) 1 :=
  (robustB2A_isRobustPINI k 1).isRobustProbingSecure (xorEncoding_isPrivate 1 k)

/-- Total gates, registers, register stages and random words. -/
theorem robustB2A_cost (k : ℕ) :
    (robustB2A k).size = 12 ∧ (robustB2A k).regCount = 3 ∧
      latency (robustB2A k) = 2 ∧ (robustB2A k).randCount = 2 :=
  ⟨rfl, (B2A.design k).regCount, (B2A.design k).latency_eq, rfl⟩

end Masking.PINIMixed
