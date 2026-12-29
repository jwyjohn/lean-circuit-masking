/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredAdd
public import Masking.Explore.PINIMixed.TableRandom

/-!
# Finite word functions in the registered compiler

A local table selects one value using one or two words of the same
share index. A shared table uses a registered product for conjunction
across indices. These constructions establish existence for every
finite function. Their table sizes can be exponential.
-/

@[expose] public section

namespace Masking.PINIModQ.Lookup
open PINIMixed PINIMixed.Pipeline BCZ

variable {n k d : ℕ} {C : Context k} {p : Block C} {S : Rel C}
  {x y : C.Run → BitVec k}

/-- Gates for a unary local table. -/
def cost (k : ℕ) := 2^k*9 + (2^k-1)

/-- A matching index permits substitution of its value in a selected row. -/
theorem selected (a : BitVec k) (f : BitVec k → BitVec k) (i : Fin (2^k)) :
    (if a = BitVec.ofFin i then f (BitVec.ofFin i) else 0) =
      if i = a.toFin then f a else 0 := by
  simp only [← Table.index_eq]
  split <;> simp_all

/-- Evaluate an arbitrary unary table locally, with the input depth. -/
def unary (f : BitVec k → BitVec k) (hs : Safe C S) (a : Pin p x d S) :
    Step p (cost k) 0 (fun b => Pin b (fun u => f (x u)) d S) := by
  let t := tabulate (m := 2^k) (f := fun i u => if i = (x u).toFin then f (x u) else 0)
    (s := fun _ => S) p 9 0 d fun b keep i => by
      let l := Table.lit b hs (f (BitVec.ofFin i))
      let m := Table.select hs (l.keep (keep a)) (BitVec.ofFin i) l.result
      exact (l.follow m).give (m.result.cast (fun u => selected (x u) f i) (by simp))
  let z := Table.collect (a := fun u => (x u).toFin) (v := fun u => f (x u))
    (Nat.two_pow_pos k) hs t.result
  exact (t.follow z).cost rfl (by simp)

/-- A local function of two shares at one index, implemented by nested tables. -/
def binary (f : BitVec k → BitVec k → BitVec k) (hs : Safe C S)
    (a : Pin p x d S) (b : Pin p y d S) :
    Step p (2^k*(cost k+8)+(2^k-1)) 0 (fun z => Pin z (fun u => f (x u) (y u)) d S) := by
  let t := tabulate (m := 2^k)
    (f := fun i u => if i = (x u).toFin then f (x u) (y u) else 0)
    (s := fun _ => S) p (cost k+8) 0 d fun _ keep i => by
      let l := unary (f (BitVec.ofFin i)) hs (keep b)
      let m := Table.select hs (l.keep (keep a)) (BitVec.ofFin i) l.result
      exact (l.follow m).give (m.result.cast
        (fun u => selected (x u) (fun v => f v (y u)) i) (max_self _))
  let z := Table.collect (a := fun u => (x u).toFin) (v := fun u => f (x u) (y u))
    (Nat.two_pow_pos k) hs t.result
  exact (t.follow z).cost rfl (by simp)

/-- Apply a binary function independently at each share index. -/
def localPair (n : ℕ) (f : BitVec k → BitVec k → BitVec k) :
    Stage n k (Fin 2) (Fin 1) :=
  localStage _ 0 0 (fun x j => f (x 0 j) (x 1 j))
    (fun _ _ _ _ _ _ hs a => binary f hs (a 0) (a 1))

/-- A registered program whose Boolean decoding computes the given word function. -/
def Realizes (f : Words n k → BitVec k) : Prop :=
  ∃ a b r d, Nonempty (Box n k 1 1 (fun x _ => f (x 0)) a b r d)

private theorem const (hn : 0 < n) (c : BitVec k) : Realizes (fun _ : Words n k => c) :=
  ⟨_,_,_,_,⟨(RegSum.constant n k c).change (fun _ _ => ite_eq_right hn.ne')
    rfl rfl rfl rfl⟩⟩

private theorem read (i : Fin n) (f : BitVec k → BitVec k) :
    Realizes (fun x : Words n k => f (x i)) := by
  let a : Stage n k (Fin 1) (Fin 1) := localStage (cost k) 0 0
    (fun x j => if j = i then f (x 0 j) else 0)
    (fun _ _ _ _ j _ hs p => unary (fun v => if j = i then f v else 0) hs (p 0))
  refine ⟨a.g,a.q,a.r,a.d,⟨⟨a,?_,rfl,rfl,rfl,rfl⟩⟩⟩
  intro x r l
  change xorSum (fun j => if j = i then f (x 0 j) else 0) = _
  simp only [show (fun j => if j = i then f (x 0 j) else 0) =
    (fun j => if j = i then f (x 0 i) else 0) from funext fun j => by
      by_cases h : j = i <;> simp [h]]
  exact xorSum_indicator i _

private theorem pair {f g : Words n k → BitVec k} (hf : Realizes f) (hg : Realizes g)
    {op : BitVec k → BitVec k → BitVec k} {a b r d : ℕ}
    (z : Op n k 2 1 (fun v _ => op (v 0) (v 1)) a b r d) :
    Realizes (fun x => op (f x) (g x)) := by
  obtain ⟨_,_,_,u,⟨p⟩⟩ := hf
  obtain ⟨_,_,_,v,⟨q⟩⟩ := hg
  let l := p.seq (Box.delay n k (0 : Fin 1) v)
  let t := (q.seq (Box.delay n k (0 : Fin 1) u)).change
    (fun _ _ => rfl) rfl rfl rfl (Nat.add_comm v u)
  exact ⟨_,_,_,_,⟨(l.pair t).seq z⟩⟩

private theorem matchAll (hn : 0 < n) (a : Words n k) (c : BitVec k) (s : Finset (Fin n)) :
    Realizes (fun x : Words n k => if ∀ j ∈ s, x j = a j then c else 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using const hn c
  | @insert i s _ ih =>
    have h := pair (op := (· &&& ·)) ih
      (read i (fun v => if v = a i then BitVec.allOnes k else 0)) (Box.product n k)
    refine Eq.mp (congrArg Realizes (funext fun x => ?_)) h
    by_cases e : x i = a i <;> simp [e]

/-- A finite sum of disjoint guarded values computes any function of the raw shares. -/
theorem universal (hn : 0 < n) (f : Words n k → BitVec k) : Realizes f := by
  have h (s : Finset (Words n k)) : Realizes (fun x => if x ∈ s then f x else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using const hn (0 : BitVec k)
    | @insert a s ha ih =>
      have z := pair (op := (· ^^^ ·)) ih (matchAll hn a (f a) Finset.univ) (Box.xor n k)
      refine Eq.mp (congrArg Realizes (funext fun x => ?_)) z
      by_cases e : x = a
      · simp [e,ha]
      · simp [e,← funext_iff]
  simpa using h Finset.univ

end Masking.PINIModQ.Lookup
