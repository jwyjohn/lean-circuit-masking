/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Width
public import Masking.Explore.PINIMixed.RobustPrefix
public import Masking.Explore.PINIMixed.TableSelect

/-!
# Registered addition modulo a public modulus

Both prefix additions use the same compiler as the registered word
adder. A delay line retains the sum during the second addition. The
difference waits two more stages for the product in the selector.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix BCZ

namespace RegSum

variable (n k : ℕ)

/-- Form a public sharing at the depth of the incoming sharing.
Each local zero carries the depth of its own input. -/
def constant (c : BitVec k) :
    Op n k 1 1 (fun _ _ => if n = 0 then 0 else c) (3*n) 0 0 0 := by
  let val := fun (_ : Data n k (Fin 1)) (j : Fin n) => if j.val = 0 then c else 0
  let st := localStage 3 0 0 val (fun b d _ _ j _ hs p => by
    let z := binary .xor hs (p 0) (p 0)
    let l := Table.lit z.next hs (if j.val = 0 then c else 0)
    let t := binary .xor hs (l.keep z.result) l.result
    exact ((z.follow l).follow t).give
      (t.result.cast (by intro u; simp [Bin.eval,val]) (by simp)))
  refine ⟨st, ?_, Nat.mul_comm _ _, Nat.mul_zero _, rfl, rfl⟩
  intro x ρ i
  change xorSum (fun j : Fin n => if j.val = 0 then c else 0) = _
  cases n with
  | zero => simp
  | succ n => exact PINIMixed.xorSum_single c

/-- The high bit of the difference is replicated separately in each row. -/
def masks : Op n k 2 1 (fun x _ => signMask (x 1)) (2*n) 0 0 0 := by
  let st := localStage 2 0 0 (fun x : Data n k (Fin 2) => fun j => signMask (x 1 j))
    (fun _ _ _ _ _ _ hs p => by
      let bit := Table.unary (.shr (k-1)) hs (p 1)
      let mask := Table.unary .neg hs bit.result
      exact (bit.follow mask).give mask.result)
  exact ⟨st,fun x _ _ => xorSum_map signMask (by simp [signMask]) signMask_linear (x 1),
    Nat.mul_comm _ _,Nat.mul_zero _,rfl,rfl⟩

/-- Select the sum or the difference with one registered word product. -/
def choose : Op n k 2 1 (fun x _ => if (x 1).msb then x 0 else x 1)
    (gates n + 6*n) (regs n + 2*n) (Product.pairs n) 2 := by
  let p := ((masks n k).pair (Box.xor n k)).seq (Box.product n k)
  let z := ((Box.delay n k (1 : Fin 2) 2).pair p).seq (Box.xor n k)
  exact z.change (fun x _ => select_eq (dec x 0) (dec x 1))
    (by unfold gates; ring) (by unfold regs; ring) (by omega) rfl

/-- The word function at each internal node, including the empty sharing. -/
def combine (q : ℕ) (a b : BitVec k) : BitVec k :=
  if n = 0 then 0 else conditionalSub q (a+b)

/-- Gate count including the registers in the two delay lines. -/
def size := 2*addGates n k + gates n + (addDepth k + 9)*n

/-- Register count of the two additions, the product and the delays. -/
def registers := 2*addRegs n k + regs n + (addDepth k + 2)*n

/-- One independent pair mask per product and unordered pair. -/
def words := (4*ksRounds k + 1)*Product.pairs n

/-- Two adder latencies and one product latency. -/
def depth := 2*addDepth k + 2

/-- The binary operation with exact costs and unconditional word semantics. -/
@[irreducible] def add (q : ℕ) : Op n k 2 1 (fun x _ => combine n k q (x 0) (x 1))
    (size n k) (registers n k) (words n k) (depth k) := by
  let c := constant n k (-BitVec.ofNat k q)
  let d := ((Box.delay n k (0 : Fin 1) 0).pair c).seq (adder n k)
  let pair : Op n k 1 2 (fun x => ![x 0, x 0 + (if n = 0 then 0 else -BitVec.ofNat k q)])
      (n*addDepth k + (3*n + addGates n k)) (n*addDepth k + addRegs n k)
      (addWords n k) (addDepth k) :=
    ((Box.delay n k (0 : Fin 1) (0+addDepth k)).pair d).change
      (fun _ _ => rfl) (by ring) (by ring) (by omega) (by omega)
  refine (((adder n k).seq pair).seq (choose n k)).change ?_ ?_ ?_ ?_ ?_
  · intro x i
    change (if (dec x 0 + dec x 1 + (if n = 0 then 0 else -BitVec.ofNat k q)).msb then
      dec x 0 + dec x 1 else dec x 0 + dec x 1 + (if n = 0 then 0 else -BitVec.ofNat k q)) = _
    by_cases hn : n = 0
    · subst n
      simp [combine,dec]
    · simp [combine,hn,conditionalSub,sub_eq_add_neg]
  · unfold size; ring
  · unfold registers; ring
  · unfold words addWords; ring
  · unfold depth; ring

end RegSum

/-- A single registered word program for addition of two Boolean residue sharings. -/
abbrev robustAddQ (n k q : ℕ) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin 2) (Fin 1) n n :=
  (RegSum.add n k q).stage.circuit

/-- The program has complete ports and valid output wires. -/
theorem robustAddQ_valid (n k q : ℕ) :
    (robustAddQ n k q).WellFormed ∧ (robustAddQ n k q).Complete :=
  (RegSum.add n k q).stage.valid

/-- With at least one share, every tape gives the sign test on the word sum. -/
theorem robustAddQ_implements (n k q : ℕ) (hn : 0 < n) :
    Implements ((robustAddQ n k q).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => conditionalSub q (s 0 + s 1)) := by
  intro x ρ i
  let a := RegSum.add n k q
  refine (congrArg xorSum (a.stage.output x ρ i)).trans ((a.correct x ρ i).trans ?_)
  exact ite_eq_right hn.ne'

/-- The exact domain for natural correctness at positive modulus. -/
theorem robustAddQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    CorrectSum ((robustAddQ n k q).toGadget (regInterp (wordInterp k))) q ↔
      n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k :=
  addition_width_iff hq (robustAddQ_implements n k q)

/-- For two XORs below the positive modulus, one extra bit suffices at every share count. -/
theorem robustAddQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 2 → Words n k) (ρ : Words (robustAddQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueOperands q x) :
    (xorSum (((robustAddQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q :=
  (robustAddQ_width_iff n k q hq).mpr (Or.inr (Or.inr (Or.inl hk))) x ρ i hx

/-- The actual extended observations satisfy PINI at every order on all word inputs. -/
theorem robustAddQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustAddQ n k q).toGadget (regInterp (wordInterp k)))
      (robustAddQ n k q).glitchExt t := by
  exact (RegSum.add n k q).stage.secure t

/-- Uniform Boolean sharings protect all pairs of secrets, including all residue pairs. -/
theorem robustAddQ_isRobustProbingSecure (n k q : ℕ) :
    IsRobustProbingSecure ((robustAddQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustAddQ (n+1) k q).glitchExt (xorEncoding (n+1) k) n :=
  (robustAddQ_isRobustPINI (n+1) k q n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Exact costs at all widths and share counts. The empty program has depth zero. -/
theorem robustAddQ_cost (n k q : ℕ) :
    (robustAddQ n k q).size = RegSum.size n k ∧
    (robustAddQ n k q).regCount = RegSum.registers n k ∧
    (robustAddQ n k q).randCount = RegSum.words n k ∧
    (robustAddQ n k q).depth regCost = if n = 0 then 0 else RegSum.depth k := by
  exact (RegSum.add n k q).cost (by decide) (by intro h; simp [h,RegSum.size,addGates,gates])

/-- The depth is logarithmic in the width independently of the number of shares. -/
theorem robustAddQ_depth_le (n k q : ℕ) (hk : 2 ≤ k) :
    (robustAddQ n k q).depth regCost ≤ 10 * Nat.clog 2 k := by
  have bound := robustKsAdd_depth_le 1 k hk
  rw [(robustKsAdd_cost 1 k).2.2.2, ite_eq_right (by decide)] at bound
  have := Nat.clog_pos (b := 2) (by decide) hk
  rw [(robustAddQ_cost n k q).2.2.2,RegSum.depth]
  split <;> omega

end Masking.PINIModQ
