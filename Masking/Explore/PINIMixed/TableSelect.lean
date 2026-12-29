/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.WordHPC
public import Masking.Explore.PINIMixed.BitRegisters

/-!
# Table selection with ordinary word gates

The top bit of the OR of a word and its negative detects a nonzero
word. One row uses this test to select a word or zero. An XOR fold
then reads a table with an arbitrary word address.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table

open Cslib.Circuits
variable {k r D g q d : ℕ}

/-- The two-share certificate supplies labels for individual probes. -/
def ctx (k r D : ℕ) : Context k where
  Run := Registered.Run k r
  Lab := {S : Registered.Scope k r // Registered.Safe S}
  sees := Subtype.val
  N := 2+r
  vec := Registered.Run.vec
  limit := D

/-- Use an existing one-probe coupling in the program builder. -/
theorem safe {S : Registered.Scope k r} (h : Registered.Safe S) :
    Safe (ctx k r D) S := ⟨⟨S,h⟩,fun _ _ he => he⟩

/-- Empty program in the two-share layout. -/
def start (k r D : ℕ) : Block (ctx k r D) :=
  let b := Registered.start k r D
  ⟨0,b.prog,b.limit,fun w => safe (b.secure w)⟩

/-- A two-share program with all probes certified by couplings. -/
def design {f h : Registered.Val k r} {S T : Registered.Scope k r}
    {F : Block (ctx k r D) → Type} (a : Step (start k r D) g q F)
    (x : Pin a.next f D S) (y : Pin a.next h d T)
    (hx : Registered.Matches S 0) (hy : Registered.Matches T 1) :
    Registered.Design k r g q D f h := by
  have hg : a.next.g = g := a.size.trans (Nat.zero_add _)
  have hz : (start k r D).regs = 0 := (Registered.start k r D).regs
  have hq : a.next.regs = q := a.count.trans (by rw [hz,Nat.zero_add])
  let b : Registered.Block k r a.next.g q D := {
    prog := a.next.prog
    regs := hq
    limit := a.next.bound
    secure := by
      intro w
      obtain ⟨l,hl⟩ := a.next.cover w
      obtain ⟨j,hj⟩ := l.2
      refine ⟨j,fun x y x' y' h => ?_⟩
      obtain ⟨e,he⟩ := hj x y x' y' h
      exact ⟨e,fun u => hl _ _ (he u)⟩ }
  exact hg ▸ (⟨b,S,T,d,⟨x.w,x.val,x.dep,x.see⟩,⟨y.w,y.val,y.dep,y.see⟩,hx,hy⟩ :
    Registered.Design k r a.next.g q D f h)

/-- First raw input. -/
def x (p : Block (ctx k r D)) : Pin p Registered.Run.x 0 (Registered.same Registered.Run.x) :=
  port p (Fin.castAdd r (0 : Fin 2)) (by intro u; simp [ctx,Registered.Run.vec])

/-- Second raw input. -/
def y (p : Block (ctx k r D)) : Pin p Registered.Run.y 0 (Registered.same Registered.Run.y) :=
  port p (Fin.castAdd r (1 : Fin 2)) (by intro u; simp [ctx,Registered.Run.vec])

/-- An input from the random tape. -/
def word (p : Block (ctx k r D)) (i : Fin r) :
    Pin p (fun u => u.ρ i) 0 (Registered.same fun u => u.ρ i) :=
  port p (Fin.natAdd 2 i) (by intro u; simp [ctx,Registered.Run.vec])

variable {C : Context k} {p : Block C} {S : Rel C} {f h : C.Run → BitVec k}

/-- A constant at level zero. -/
def lit (p : Block C) (hs : Safe C S) (a : BitVec k) :
    Step p 1 0 (fun b => Pin b (fun _ => a) 0 S) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g := ⟨.gate (.const a),Fin.elim0⟩
  exact addLine (p := p) l hs (Nat.zero_le _) (fun _ => rfl) rfl
    (fun u v _ => comb (p := p) l rfl u v (fun i => Fin.elim0 i))

/-- An arithmetic negation or logical shift uses the incoming cone. -/
def unary (op : Un) (hs : Safe C S) (a : Pin p f d S) :
    Step p 1 0 (fun b => Pin b (fun u => op.eval (f u)) d S) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g := ⟨.gate (op.toOp k), fun _ => a.w⟩
  refine addLine (p := p) l hs (a.dep ▸ p.bound a.w) ?_ ?_
    (fun u v h => comb (p := p) l rfl u v fun _ => a.see u v h)
  · intro u
    rw [← a.val u]
    cases op <;> rfl
  · rw [← a.dep, ← Nat.zero_max (p.prog.trace _ _ a.w)]
    cases op <;> rfl

private theorem top {z : BitVec k} (hz : z ≠ 0) :
    (z ||| -z) >>> (k-1) = (1 : BitVec k) := by
  have hn : 0 < z.toNat := by
    by_contra! h
    exact hz (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero h))
  have hk : 0 < k := by
    by_contra! e
    have h := z.isLt
    have := show 2^k = 1 by rw [Nat.eq_zero_of_le_zero e, pow_zero]
    omega
  have hm : (z ||| -z).msb = true := by
    rw [BitVec.msb_or,BitVec.msb_eq_decide,BitVec.msb_eq_decide,
      BitVec.toNat_neg_of_pos (by simpa [BitVec.lt_def] using hn)]
    have := Nat.two_pow_pred_add_two_pow_pred hk
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ushiftRight]
  by_cases h : j = 0
  · subst j
    rw [BitVec.msb_eq_getLsbD_last] at hm
    simpa [hk] using hm
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [h]

/-- A full-word equality mask gates one candidate value. -/
theorem select_eq (a b v : BitVec k) :
    ((((a ^^^ b) ||| -(a ^^^ b)) >>> (k-1)) - 1) &&& v = if a = b then v else 0 := by
  by_cases e : a = b
  · simp [e,BitVec.neg_one_eq_allOnes]
  · rw [top (mt BitVec.xor_eq_zero_iff.mp e)]
    simp [e]

/-- One comparison and masked word. -/
def select {e : ℕ} (hs : Safe C S) (a : Pin p f d S) (b : BitVec k) (v : Pin p h e S) :
    Step p 8 0 (fun q => Pin q (fun u => if f u = b then h u else 0) (max d e) S) := by
  let c := lit p hs b
  let z := binary .xor hs (c.keep a) c.result
  let m := unary .neg hs z.result
  let o := binary .or hs (m.keep z.result) m.result
  let t := unary (.shr (k-1)) hs o.result
  let i := lit t.next hs 1
  let l := binary .sub hs (i.keep t.result) i.result
  let w := (((((c.follow z).follow m).follow o).follow t).follow i).follow l
  let g := binary .and hs l.result (w.keep v)
  exact (w.follow g).give (g.result.cast (fun _ => select_eq ..) (by omega))

/-- XOR a family of terms known to vanish off one index. -/
def collect {m : ℕ} {v : C.Run → BitVec k} {a : C.Run → Fin m}
    (hm : 0 < m) (hs : Safe C S) (w : ∀ i, Pin p (fun u => if i = a u then v u else 0) d S) :
    Step p (m-1) 0 (fun b => Pin b v d S) := by
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m =>
    let l := foldXor hs (w 0) (fun u (i : Fin m) => if i.succ = a u then v u else 0)
      (fun i => w i.succ)
    refine l.give (l.result.cast ?_ rfl)
    intro u
    exact (xorSum_succ (fun i => if i = a u then v u else 0)).symm.trans (xorSum_indicator _ _)

end Masking.PINIMixed.Pipeline.Table
