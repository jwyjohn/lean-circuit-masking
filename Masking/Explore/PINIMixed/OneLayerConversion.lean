/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerTable
public import Masking.Explore.PINIMixed.RegisterLower
public import Batteries.Data.BitVec.Lemmas

/-!
# Least depth of conversion in the explicit register model

Use the word ring for arithmetic output and the product of one-bit
rings for Boolean output. Both have a bijection with one word. The
same point-function construction therefore works in both directions.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline RegisterCover
variable {n k t : ℕ}

namespace Pipeline.OneLayer

/-- Ring elements for Boolean outputs are tuples of one-bit words. -/
def bits (k : ℕ) : (Fin k → BitVec 1) ≃ BitVec k where
  toFun v := BitVec.ofFnLE fun i => (v i).getLsbD 0
  invFun x i := BitVec.ofBool (x.getLsbD i)
  left_inv v := by
    funext i
    dsimp only
    rw [BitVec.getLsbD_ofFnLE,dite_eq_left i.isLt]
    exact (by decide : ∀ a : BitVec 1, BitVec.ofBool (a.getLsbD 0) = a) (v i)
  right_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]

/-- Summing in the product ring decodes by XOR. -/
theorem decode_bits (x : Fin n → BitVec k) : decode (bits k) x = (bits k).symm (xorSum x) := by
  induction n with
  | zero =>
    funext i
    simp [decode,bits]
  | succ n ih =>
    unfold decode at *
    rw [Fin.sum_univ_succ,ih,xorSum_succ]
    funext i
    simp only [Pi.add_apply,bits,Equiv.coe_fn_symm_mk,BitVec.getLsbD_xor]
    exact (by decide : ∀ a b : Bool,
      BitVec.ofBool a + BitVec.ofBool b = BitVec.ofBool (a ^^ b)) _ _

/-- Conditions and exact costs of one depth-one conversion. -/
def Spec (c : RegisteredConversion n k) (E F : Encoding n (BitVec k)) : Prop :=
  c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
  Implements (gadget c) E F (fun s => s) ∧ (∀ u, IsRobustPINI (gadget c) c.glitchExt u) ∧
  c.size = gates n k (points n k) ∧ c.regCount = points n k*(n+terms n) ∧
  c.randCount = points n k*words n ∧ c.depth regCost = 1

/-- Convert between any input decoder and a ring output decoder. -/
theorem spec {R : Type} [CommRing R] (e : R ≃ BitVec k) (o : Fin n)
    (E F : Encoding n (BitVec k)) (hf : ∀ x, decode e x = e.symm (F.decode x)) :
    Spec (table e o (fun x => e.symm (E.decode x))).stage.indexedCircuit E F := by
  let T := table e o (fun x => e.symm (E.decode x))
  rw [Stage.indexedCircuit_eq]
  refine ⟨T.stage.valid.1,T.stage.valid.2,rfl,?_,T.stage.secure,?_⟩
  · intro x a i
    rw [Subsingleton.elim i 0]
    refine (congrArg F.decode (T.stage.output x a 0)).trans (e.symm.injective ?_)
    rw [← hf]
    exact T.correct x a
  obtain ⟨g,r,w,d⟩ := T.stage.cost_exact
  have hn : n ≠ 0 := by have := o.isLt; omega
  rw [ite_eq_right hn] at d
  exact ⟨g.trans T.size,r.trans T.regs,w.trans T.tape,d.trans T.depth⟩

end Pipeline.OneLayer
open OneLayer

/-- Depth-one A2B for n positive, by summation in the product of bit rings. -/
abbrev oneLayerA2B (n k : ℕ) [NeZero n] : RegisteredConversion n k :=
  (OneLayer.table (bits k) (0 : Fin n) (fun x => (bits k).symm (∑ i, x i))).stage.indexedCircuit

/-- Depth-one B2A for n positive, by summation in the word ring. -/
abbrev oneLayerB2A (n k : ℕ) [NeZero n] : RegisteredConversion n k :=
  (OneLayer.table (Equiv.refl (BitVec k)) (0 : Fin n) xorSum).stage.indexedCircuit

/-- Full correctness, robust PINI, layout and cost of the single-layer A2B. -/
theorem oneLayerA2B_spec (n k : ℕ) [NeZero n] :
    Spec (oneLayerA2B n k) (addEncoding n (BitVec k)) (xorEncoding n k) :=
  OneLayer.spec (bits k) (0 : Fin n) (addEncoding n (BitVec k)) (xorEncoding n k) decode_bits

/-- Full correctness, robust PINI, layout and cost of the single-layer B2A. -/
theorem oneLayerB2A_spec (n k : ℕ) [NeZero n] :
    Spec (oneLayerB2A n k) (xorEncoding n k) (addEncoding n (BitVec k)) :=
  OneLayer.spec (Equiv.refl (BitVec k)) (0 : Fin n)
    (xorEncoding n k) (addEncoding n (BitVec k)) (fun _ => rfl)

/-- Attainable depths of well-formed robust PINI conversions with exact marks. -/
def conversionDepths (t : ℕ) (E F : Encoding n (BitVec k)) : Set ℕ :=
  {d | ∃ c : RegisteredConversion n k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
    Implements (gadget c) E F (fun s => s) ∧ IsRobustPINI (gadget c) c.glitchExt t ∧
    c.depth regCost = d}

/-- Every nontrivial share count, width and positive order has minimum depth one. -/
theorem oneLayer_minima (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    IsLeast (conversionDepths t (addEncoding n (BitVec k)) (xorEncoding n k)) 1 ∧
    IsLeast (conversionDepths t (xorEncoding n k) (addEncoding n (BitVec k))) 1 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · obtain ⟨v,_,m,i,p,_,_,_,d⟩ := oneLayerA2B_spec n k
    refine ⟨⟨_,v,m,i,p t,d⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_depth_of_isRobustPINI c hm hn hk ht (.inr hi) hp
  · obtain ⟨v,_,m,i,p,_,_,_,d⟩ := oneLayerB2A_spec n k
    refine ⟨⟨_,v,m,i,p t,d⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_depth_of_isRobustPINI c hm hn hk ht (.inl hi) hp

end Masking.PINIMixed
