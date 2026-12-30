/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TableRandom

/-!
# A single register stage for two-share conversions

The second branch sends a masked address. The first branch sends a table
with one independent pad per entry. At fixed inputs the address and the
whole table are a permutation of the tape. The second output is a local
selection of the pad at that address.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table

open Registered (Run Val Scope Matches localY localX matchY)
variable {k : ℕ} {C : Context k} {p : Block C} {S : Rel C} {d : ℕ}

/-- Look up a word using gates on a common cone label. -/
def read (a : C.Run → BitVec k) (v : C.Run → Fin (2^k) → BitVec k) (hs : Safe C S)
    (w : Pin p a d S) (b : ∀ i, Pin p (fun u => v u i) d S) :
    Step p (2^k*8+(2^k-1)) 0 (fun q => Pin q (fun u => v u (a u).toFin) d S) := by
  let t := tabulate (f := fun i u => if i = (a u).toFin then v u (a u).toFin else 0)
    (s := fun _ => S) p 8 0 d fun _ keep i => by
      let z := select hs (keep w) (BitVec.ofFin i) (keep (b i))
      refine z.give (z.result.cast ?_ (max_self _))
      intro u
      simp only [index_eq]
      split
      · rename_i e
        rw [e]
      · rfl
  let z := collect (a := fun u => (a u).toFin) (v := fun u => v u (a u).toFin)
    (Nat.pow_pos (by decide)) hs t.result
  exact (t.follow z).cost rfl (by simp)

/-- The first tape word masks the address. Each other word masks one row. -/
abbrev words (k : ℕ) := 2^k+1

/-- The entire address is masked by the first tape word. -/
def addr : Val k (words k) := fun u => u.y ^^^ u.ρ 0

/-- A target operation and a masking operation that is injective in the pad. -/
structure Pair where
  /-- Operation on the raw inputs. -/
  op : Bin
  /-- Operation to mask a result. -/
  hide : Bin
  /-- Recover the pad at fixed inputs. -/
  inj : ∀ {k : ℕ} (x : BitVec k), Function.Injective (hide.eval x)

namespace Pair
variable (P : Pair)

/-- The sum is masked with XOR. -/
def a2b : Pair := ⟨.add,.xor,fun _ _ _ h => (BitVec.xor_right_inj _).mp h⟩

/-- The XOR is masked with subtraction. -/
def b2a : Pair := ⟨.xor,.sub,fun _ _ _ h => sub_right_injective h⟩

/-- Registered entry at a given address. -/
def entry (u : Run k (words k)) (i : Fin (2^k)) : BitVec k :=
  P.hide.eval (P.op.eval u.x (BitVec.ofFin i ^^^ u.ρ 0)) (u.ρ i.succ)

/-- All signals after the single register layer. -/
def bus (u : Run k (words k)) : Fin (words k) → BitVec k := Fin.cons (addr u) (P.entry u)

/-- When the first shares agree, one tape permutation matches the
address and all table entries together. -/
theorem matchBus : Matches (fun u v : Run k (words k) => P.bus u = P.bus v) 0 := by
  apply Registered.matchTuple
  intro x y a b e
  have h₀ : a 0 = b 0 := (BitVec.xor_right_inj y).mp (congrFun e 0)
  funext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i =>
    have he : P.entry ⟨x,y,a⟩ i = P.entry ⟨x,y,b⟩ i := congrFun e i.succ
    simp only [entry,h₀] at he
    exact P.inj _ he

/-- The other branch selects the pad locally. -/
def other : Val k (words k) := fun u => u.ρ (addr u).toFin.succ

/-- The selected entry contains the specified operation on the original words. -/
def value : Val k (words k) := fun u => P.hide.eval (P.op.eval u.x u.y) (other u)

/-- The selected address cancels the address mask. -/
theorem lookup (u : Run k (words k)) : P.entry u (addr u).toFin = P.value u := by
  change P.hide.eval (P.op.eval u.x (addr u ^^^ u.ρ 0)) (other u) = _
  rw [show addr u ^^^ u.ρ 0 = u.y by simp [addr,BitVec.xor_assoc]]
  rfl

/-- One independently masked and registered table row. -/
def store (p : Block (ctx k (words k) 1)) (i : Fin (2^k)) :
    Step p 5 1 (fun q => Pin q (fun u => P.entry u i) 1 (fun u v => P.bus u = P.bus v)) := by
  have hs : Safe (ctx k (words k) 1) localX := safe Registered.safeX
  let c := lit p hs (BitVec.ofFin i)
  let a := binary .xor hs c.result ((word c.next 0).use fun _ _ h => congrFun h.2 0)
  let t := binary P.op hs ((x a.next).use fun _ _ h => h.1) a.result
  let u := binary P.hide hs t.result ((word t.next i.succ).use fun _ _ h => congrFun h.2 _)
  let z := reg u.result (by exact le_rfl)
  exact ((((c.follow a).follow t).follow u).follow z).give
    (z.result.use fun _ _ h => congrFun h i.succ)

/-- A table, one address register and two selections. -/
@[irreducible] def circuitDesign (k : ℕ) : Registered.Design k (words k)
    (2+(2^k*8+(2^k-1))+2^k*5+(2^k*8+(2^k-1))) (1+2^k) 1 P.value other := by
  let p := start k (words k) 1
  have hs : Safe (ctx k (words k) 1) localY := safe Registered.safeY
  let u := binary .xor hs ((y p).use fun _ _ h => h.1) ((word p 0).use fun _ _ h => congrFun h.2 0)
  let b := reg u.result (by exact le_rfl)
  let masks := read (C := ctx k (words k) 1) addr (fun v i => v.ρ i.succ) hs (b.keep u.result)
    (fun i => (word b.next i.succ).use fun _ _ h => congrFun h.2 _)
  let t := tabulate (C := ctx k (words k) 1) (f := fun i v => P.entry v i)
    (s := fun _ v w => P.bus v = P.bus w)
    masks.next 5 1 1 (fun q _ i => P.store q i)
  let w := (t.keep (masks.keep b.result)).use (T := fun v z : Run k (words k) => P.bus v = P.bus z)
    fun v z h => show addr v = addr z from congrFun h 0
  let l := read addr P.entry (safe ⟨0,P.matchBus⟩) w t.result
  let a := ((((u.follow b).follow masks).follow t).follow l).cost
    (b := 1+2^k) rfl (by simp)
  exact design a (l.result.cast P.lookup rfl) (l.keep (t.keep masks.result)) P.matchBus matchY

/-- The number of gates includes all word comparisons and the two XOR folds. -/
theorem cost (k : ℕ) :
    (P.circuitDesign k).circuit.size = 23*2^k ∧
    (P.circuitDesign k).circuit.regCount = 1+2^k ∧
    (P.circuitDesign k).circuit.randCount = 2^k+1 ∧
    latency (P.circuitDesign k).circuit = 1 := by
  refine ⟨?_,(P.circuitDesign k).regCount,rfl,(P.circuitDesign k).latency_eq⟩
  change 2+(2^k*8+(2^k-1))+2^k*5+(2^k*8+(2^k-1)) = _
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

end Pair
end Masking.PINIMixed.Pipeline.Table
