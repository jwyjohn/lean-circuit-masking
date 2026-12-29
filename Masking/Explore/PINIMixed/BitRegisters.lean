/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.BitCoupling
public import Masking.Explore.PINIMixed.RegisteredA2B

/-!
# A one-word B2A with explicit registers for every width

Compute the two branch words once. At each position, isolate the two
bits with a constant mask and register both results. Register their
XOR before assembling the output. Every position uses the same tape.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Registered.BitB2A

open Cslib.Circuits

variable {k g q m : ℕ}

/-- A one-bit mask from a constant gate has an empty input cone. -/
def constant (p : Block k 1 g q 3) (i : ℕ) :
    Step p q (fun _ => BitVec.twoPow k i) 0 (fun _ _ => True) := by
  let l : Line (regSignature (wordSignature k)) (2 + 1) g :=
    ⟨.gate (.const (BitVec.twoPow k i)), Fin.elim0⟩
  refine extend l ⟨0, fun _ _ _ _ _ => ⟨Equiv.refl _, fun _ => trivial⟩⟩
    (by decide) (fun _ => rfl) rfl (fun u v _ => comb l rfl u v ?_)
  intro j
  exact Fin.elim0 j

/-- A pair of branches with the cones of the two original calculations. -/
structure Branches (k g q : ℕ) where
  /-- Program ending after both branches have been computed. -/
  block : Block k 1 g q 3
  /-- The first branch uses the raw input and tape. -/
  x : Pin block first 0 localX
  /-- The second branch reads one register and the other input. -/
  y : Pin block second 1 middle

/-- Five combinational gates and one register produce both words. -/
def branches (k : ℕ) : Branches k 6 1 := by
  let p := start k 1 3
  let a := binary .xor safeX ((X p).see fun _ _ h => h.1)
    ((R p 0).see fun _ _ h => congrFun h.2 0)
  let ar := register a.last (by decide)
  let u := binary .sub safeX ((X ar.next).see fun _ _ h => h.1)
    ((R ar.next 0).see fun _ _ h => congrFun h.2 0)
  let t := binary .xor safeX u.last (u.keep (ar.keep a.last))
  let v := binary .xor safeMiddle ((t.keep (u.keep ar.last)).see fun _ _ h => h.2)
    ((Y t.next).see fun _ _ h => h.1)
  let w := binary .sub safeMiddle v.last ((Y v.next).see fun _ _ h => h.1)
  exact ⟨w.next, w.keep (v.keep t.last), w.last⟩

/-- One bit of the arithmetic share, isolated by a register after the XOR. -/
structure Position (p : Branches k g q) (i : ℕ) where
  /-- Both original words remain available. -/
  next : Branches k (g+7) (q+3)
  /-- Agreement on the output word implies agreement on this bit. -/
  value : Pin next.block (fun u => bit i (result u)) 3 (same result)
  /-- Earlier partial sums remain available. -/
  keep : ∀ {f : Val k 1}, Pin p.block f 3 (same result) → Pin next.block f 3 (same result)

/-- Isolate the two bits, XOR the registered values and register the result. -/
def position (p : Branches k g q) (i : ℕ) : Position p i := by
  let c := constant p.block i
  let x := binary .and safeX (c.keep p.x) (c.last.see fun _ _ _ => trivial)
  let xr := register x.last (by decide)
  let y := binary .and safeMiddle (xr.keep (x.keep (c.keep p.y)))
    ((xr.keep (x.keep c.last)).see fun _ _ _ => trivial)
  let yr := register y.last (by decide)
  let z := binary .xor (S := pair i) ⟨0, matchPair i⟩ (yr.last.see fun _ _ h => h.1)
    ((yr.keep (y.keep xr.last)).see fun _ _ h => h.2)
  let zr := register (z.last.change (T := pair i) (combine_bit i) rfl fun _ _ h => h)
    (by decide)
  let keep {f : Val k 1} {d : ℕ} {S : Scope k 1} (a : Pin p.block f d S) :=
    zr.keep (z.keep (yr.keep (y.keep (xr.keep (x.keep (c.keep a))))))
  exact ⟨⟨zr.next, keep p.x, keep p.y⟩,
    zr.last.see (fun _ _ h => congrArg (bit i) h), fun a => keep a⟩

/-- The partial output through bit `m`. All assembly gates use one common coupling. -/
structure State (k g q m : ℕ) where
  /-- Program and branch certificates. -/
  p : Branches k g q
  /-- Partial arithmetic share. -/
  acc : Pin p.block (fun u => parts (result u) m) 3 (same result)

/-- Appending one bit costs seven gates for the bit and one XOR for assembly. -/
def step (s : State k g q m) : State k (g+8) (q+3) (m+1) := by
  let a := position s.p (m+1)
  let z := binary .xor (S := same result) ⟨0, matchResult⟩ (a.keep s.acc) a.value
  exact ⟨⟨z.next, z.keep a.next.x, z.keep a.next.y⟩, z.last⟩

/-- The bit calculations run at the same depth for all word widths. -/
def loop (k : ℕ) : (m : ℕ) → State k (13 + 8*m) (4 + 3*m) m
  | 0 =>
    let a := position (branches k) 0
    ⟨a.next, a.value⟩
  | m+1 => by
    rw [Nat.mul_succ 8, Nat.mul_succ 3, ← Nat.add_assoc, ← Nat.add_assoc]
    exact step (loop k m)

/-- Finish the first output and form the second share directly from share one and the tape. -/
def design (k : ℕ) :
    Design k 1 (13 + 8*(k-1) + 1) (4 + 3*(k-1)) 3 result mask := by
  let s := loop k (k-1)
  let b := binary .xor safeY ((Y s.p.block).see fun _ _ h => h.1)
    ((R s.p.block 0).see fun _ _ h => congrFun h.2 0)
  exact ⟨b.next, same result, localY, 0,
    b.keep (s.acc.change (fun u => parts_all (result u)) rfl fun _ _ h => h),
    b.last, matchResult, matchY⟩

end Registered.BitB2A

open Registered

/-- A two-share B2A with one random word and three register stages. -/
def oneRandRobustB2A (k : ℕ) : RegConversion k := (BitB2A.design k).circuit

/-- Both output wires exist and the layout covers every input. -/
theorem oneRandRobustB2A_valid (k : ℕ) :
    (oneRandRobustB2A k).WellFormed ∧ (oneRandRobustB2A k).Complete :=
  ⟨(BitB2A.design k).wellFormed, (BitB2A.design k).complete⟩

/-- The arithmetic sum of the two outputs is the XOR of the two inputs. -/
theorem oneRandRobustB2A_implements (k : ℕ) :
    Implements ((oneRandRobustB2A k).toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s := by
  intro x ρ i
  change Fin 1 → BitVec k at ρ
  unfold oneRandRobustB2A
  rw [Subsingleton.elim i 0, (BitB2A.design k).output]
  simp [BitB2A.result, addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two]

/-- The circuit has glitch-robust PINI at every order. -/
theorem oneRandRobustB2A_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((oneRandRobustB2A k).toGadget (regInterp (wordInterp k)))
      (oneRandRobustB2A k).glitchExt t :=
  (BitB2A.design k).secure t

/-- The XOR encoding gives privacy for one extended probe. -/
theorem oneRandRobustB2A_isRobustProbingSecure (k : ℕ) :
    IsRobustProbingSecure ((oneRandRobustB2A k).toGadget (regInterp (wordInterp k)))
      (oneRandRobustB2A k).glitchExt (xorEncoding 2 k) 1 :=
  (oneRandRobustB2A_isRobustPINI k 1).isRobustProbingSecure (xorEncoding_isPrivate 1 k)

/-- Gate count including registers, register count, register depth and number of random words. -/
theorem oneRandRobustB2A_cost (k : ℕ) :
    (oneRandRobustB2A k).size = 14 + 8 * (k - 1) ∧
    (oneRandRobustB2A k).regCount = 4 + 3 * (k - 1) ∧
    latency (oneRandRobustB2A k) = 3 ∧ (oneRandRobustB2A k).randCount = 1 :=
  ⟨show 13 + 8 * (k - 1) + 1 = _ by omega, (BitB2A.design k).regCount,
    (BitB2A.design k).latency_eq, rfl⟩

/-- The least random word count for two shares and a positive PINI order.
Only explicit register operations stop the glitch cones. At widths zero
and one the direct wiring of the two input shares suffices. -/
theorem isLeast_randCount_isRobustPINI_b2a (k t : ℕ) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      Implements (c.toGadget (regInterp (wordInterp k))) (xorEncoding 2 k)
        (addEncoding 2 (BitVec k)) (fun s => s) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t ∧ c.randCount = w}
      (if k ≤ 1 then 0 else 1) := by
  split
  · refine ⟨⟨(A2B.direct k).circuit, (A2B.direct k).wellFormed, rfl, ?_,
      (A2B.direct k).secure t, rfl⟩, fun _ _ => Nat.zero_le _⟩
    intro x ρ i
    change Fin 0 → BitVec k at ρ
    rw [Subsingleton.elim i 0, (A2B.direct k).output]
    simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two,
      add_eq_xor_goubinU (x 0 0) (x 0 1) 0 (by omega), goubinU]
  · refine ⟨⟨oneRandRobustB2A k, (oneRandRobustB2A_valid k).1, rfl,
      oneRandRobustB2A_implements k, oneRandRobustB2A_isRobustPINI k t, rfl⟩, ?_⟩
    rintro _ ⟨c,_,_,hi,hp,rfl⟩
    by_contra hw
    have : IsEmpty (Fin c.randCount) := Fin.isEmpty_iff.mpr (by omega)
    exact not_isPINI_b2a_of_subsingleton (by omega) hi
      ((hp.mono ht).isPINI (c.isExtension_glitchExt _))

end Masking.PINIMixed
