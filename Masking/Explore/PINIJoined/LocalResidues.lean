/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.ManyPaths
public import Masking.Explore.PINIModQ.RegisteredDecode
public import Masking.Explore.PINIModQ.Decode
public import Masking.Explore.PINIModQ.TreeWidth

/-!
# Share-wise residue sums before bit decoding

Each row uses the sum, one constant, the difference, two mask operations
and three gates for selection. All these operations are local.
-/

@[expose] public section

namespace Masking.PINIJoined.ResidueFold
open PINIMixed PINIMixed.Pipeline PINIModQ

variable {n k m l q : ℕ}

/-- The exact operation at one share index on unrestricted word inputs. -/
def plus (q : ℕ) (a b : BitVec k) := conditionalSub q (a+b)

/-- The local adder reads no random port and introduces no registers. -/
def localAdd (n k q : ℕ) : Stage n k (Fin 2) (Fin 1) :=
  localStage 8 0 0 (fun x j => plus q (x 0 j) (x 1 j)) (fun _ z _ _ _ _ hs p => by
    let a := binary .add hs (p 0) (p 1)
    let b := Table.lit a.next hs (BitVec.ofNat k q)
    let c := binary .sub hs (b.keep a.result) b.result
    let d := Table.unary (.shr (k-1)) hs c.result
    let e := Table.unary .neg hs d.result
    let f := binary .xor hs (e.keep (d.keep (c.keep (b.keep a.result))))
      (e.keep (d.keep c.result))
    let g := binary .and hs (f.keep e.result) f.result
    let h := binary .xor hs (g.keep (f.keep (e.keep (d.keep c.result)))) g.result
    exact (((((((a.follow b).follow c).follow d).follow e).follow f).follow g).follow h).give
      (h.result.cast (fun _ => select_eq _ _) (by simp)))

/-- Right-associated sum of a nonempty column. -/
def column (q : ℕ) : (m : ℕ) → (Fin (m+1) → BitVec k) → BitVec k
  | 0,x => x 0
  | m+1,x => plus q (x 0) (column q m fun i => x i.succ)

/-- The vector supplied to either decoder. -/
def shares (q : ℕ) (x : Data n k (Fin (m+1))) : Fin n → BitVec k :=
  fun j => column q m fun i => x i j

/-- Actual stages realize all columns on independent local wires. -/
def block (n k q m : ℕ) (i : Fin (m+1) → Fin l) :
    PartialSum n k l (fun x y => y = shares q (fun u => x (i u))) (m*(n*8)) 0 0 0 := by
  induction m with
  | zero =>
    exact ⟨(Box.delay n k (i 0) 0).stage,fun _ _ => rfl,by change n*0 = _; simp,
      Nat.mul_zero _,rfl,rfl⟩
  | succ m ih =>
    let L : PartialSum n k l (fun x y => y = x (i 0)) 0 0 0 0 :=
      ⟨(Box.delay n k (i 0) 0).stage,fun _ _ => rfl,Nat.mul_zero _,Nat.mul_zero _,rfl,rfl⟩
    rw [show (m+1)*(n*8) = 0 + m*(n*8) + n*8 by ring]
    refine L.join (ih (fun j => i j.succ)) (localAdd n k q) rfl (Nat.mul_zero _) rfl rfl ?_
    rintro x y z t rfl rfl
    rfl

/-- One program for all the local additions. -/
def stage (n k q m : ℕ) : Stage n k (Fin (m+1)) (Fin 1) :=
  (block n k q m id).stage

/-- The result on the only output position. -/
theorem run (x : Data n k (Fin (m+1))) (r : Tape k (stage n k q m).r) :
    (stage n k q m).run x r 0 = shares q x :=
  (block n k q m id).correct x r

/-- Canonical input shares at every position of every operand. -/
def Canonical (q : ℕ) (x : Data n k (Fin l)) := ∀ i, ResidueShares q (x i)

/-- The natural sum before the final remainder. -/
def total (x : Data n k (Fin l)) := ∑ i, ∑ j, (x i j).toNat

/-- Correctness of one conditional subtraction on every pair of residues. -/
def LocalExact (k q : ℕ) : Prop :=
  ∀ a b : BitVec k, a.toNat < q → b.toNat < q →
    (plus q a b).toNat = (a.toNat+b.toNat)%q

/-- The exact domain of a local addition. -/
theorem local_iff (k q : ℕ) (hq : 0 < q) :
    LocalExact k q ↔ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k := by
  have h := addition_width_iff (n := 1) (k := k) hq
    (G := (addQ 1 k q).toGadget (wordInterp k)) (addQ_implements 1 k q)
  simp only [one_ne_zero,false_or] at h
  rw [← h]
  constructor
  · intro v x r i hx
    have e := addQ_implements 1 k q (by decide) x r i
    exact (congrArg BitVec.toNat e).trans (v _ _ (hx 0) (hx 1))
  intro v a b ha hb
  obtain ⟨u,hu⟩ := xorEncoding_isSurjective 0 k a
  obtain ⟨w,hw⟩ := xorEncoding_isSurjective 0 k b
  change xorSum u = a at hu
  change xorSum w = b at hw
  have e := v ![u,w] 0 0 (by
    intro i
    fin_cases i
    · exact hu.symm ▸ ha
    exact hw.symm ▸ hb)
  have f : xorSum (((addQ 1 k q).toGadget (wordInterp k)).output ![u,w] 0 0) =
      plus q (xorSum u) (xorSum w) := addQ_implements 1 k q (by decide) ![u,w] 0 0
  simpa only [f,Matrix.cons_val_zero,Matrix.cons_val_one,hu,hw] using e

/-- A correct row operation lifts to any number of operands. -/
theorem column_value (hq : 0 < q) (h : LocalExact k q) (x : Fin (m+1) → BitVec k)
    (hx : ∀ i, (x i).toNat < q) :
    (column q m x).toNat = (∑ i, (x i).toNat) % q := by
  induction m with
  | zero => rw [column,Fin.sum_univ_one,Nat.mod_eq_of_lt (hx 0)]
  | succ m ih =>
    have e := ih (fun i => x i.succ) (fun i => hx _)
    rw [column,h _ _ (hx 0) (e.trans_lt (Nat.mod_lt _ hq)),e,
      Fin.sum_univ_succ (fun i => (x i).toNat),Nat.add_mod_mod]

/-- The decoder input is canonical and has the right sum modulo q. -/
theorem shares_value (hq : 0 < q) (h : LocalExact k q)
    (x : Data n k (Fin (m+1))) (hx : Canonical q x) :
    ResidueShares q (shares q x) ∧ (∑ j, (shares q x j).toNat) % q = total x % q := by
  have e (j) : (shares q x j).toNat = (∑ i, (x i j).toNat) % q :=
    column_value hq h _ (fun i => hx i j)
  refine ⟨fun j => (e j).trans_lt (Nat.mod_lt _ hq),?_⟩
  simp only [e,total]
  rw [Finset.sum_comm (f := fun i j => (x i j).toNat),← Finset.sum_nat_mod]

end Masking.PINIJoined.ResidueFold
