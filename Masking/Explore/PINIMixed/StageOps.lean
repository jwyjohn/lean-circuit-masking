/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.StageComposition
public import Masking.Explore.PINIMixed.WordHPC
public import Masking.Explore.PINIMixed.Cells

/-!
# Operations on Boolean sharings at a common depth

The output specification can refer to the original shares. Sequential
composition uses a second operation on the decoded Boolean words.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline

variable {n k m l h a b c d e f g r s : ℕ}

/-- Left shift, XOR, delay and wiring use only local cones. -/
def localModel (g q d : ℕ) (val : Data n k (Fin m) → Fin n → BitVec k) :
    Model n k (Fin m) (Fin 1) where
  r := 0
  g := g
  q := q
  d := d
  run x _ _ := val x
  Lab := Fin n
  need := id
  out := id
  index _ := rfl
  view _ _ _ _ _ := True
  raw j := j.elim0

/-- Compile one local row for each share index. -/
def localStage (g q d : ℕ) (val : Data n k (Fin m) → Fin n → BitVec k)
    (row : ∀ {C : Context k} (p : Block C) (z : ℕ) (x : C.Run → Data n k (Fin m))
      (S : Rel C) (j : Fin n), z + d ≤ C.limit → Safe C S →
      (∀ i, Pin p (fun u => x u i j) z S) →
      Step p g q (fun b => Pin b (fun u => val (x u) j) (z+d) S)) :
    Stage n k (Fin m) (Fin 1) where
  toModel := localModel (n*g) (n*q) d val
  sim P _ _ := ⟨P,le_rfl,fun _ hi => Finset.mem_union_right _ hi,
    fun _ _ _ => ⟨Equiv.refl _,fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩⟩
  build := by
    intro C p z x _ S hd inputs _ safe
    let t := tabulate (f := fun j u => val (x u) j) (s := S) p g q (z+d)
      fun b keep j => row b z x (S j) j hd ((safe j).weaken fun _ _ h => h.1)
        (fun i => keep (inputs i j))
    exact t.give fun _ j => (t.result j).use fun _ _ e => e.1

/-- A delay line of the specified length. -/
def delayPin {C : Context k} {p : Block C} {v : C.Run → BitVec k} {S : Rel C}
    (x : Pin p v a S) (d : ℕ) (hd : a+d ≤ C.limit) :
    Step p d d (fun b => Pin b v (a+d) S) := by
  induction d with
  | zero => exact stay p x
  | succ d ih =>
    let t := ih (by omega)
    let z := reg t.result hd
    exact (t.follow z).give (z.result.use x.same)

/-- Decode each Boolean input. -/
def dec (x : Data n k (Fin m)) : Fin m → BitVec k := fun i => xorSum (x i)

/-- A Boolean output specification and exact resource counts for a stage. -/
structure Box (n k m l : ℕ) (val : Data n k (Fin m) → Fin l → BitVec k)
    (g q r d : ℕ) where
  /-- The compiled stage. -/
  stage : Stage n k (Fin m) (Fin l)
  /-- Decoding on every tape. -/
  correct : ∀ x a i, xorSum (stage.run x a i) = val x i
  /-- Gates including registers. -/
  gates : stage.g = g
  /-- Explicit registers. -/
  regs : stage.q = q
  /-- Declared random inputs. -/
  words : stage.r = r
  /-- Common depth of the outputs. -/
  depth : stage.d = d

/-- A stage that uses decoded input words only in its specification. -/
abbrev Op (n k m l : ℕ) (val : (Fin m → BitVec k) → Fin l → BitVec k) :=
  Box n k m l (fun x => val (dec x))

namespace Box

variable {v w : Data n k (Fin m) → Fin l → BitVec k}
  {y : (Fin l → BitVec k) → Fin h → BitVec k}
  (A : Box n k m l v a b r d)

/-- Change the specification using equations proved at the word level. -/
def change (hv : ∀ x i, v x i = w x i) (hg : a = e) (hq : b = f) (hr : r = s) (hd : d = g) :
    Box n k m l w e f s g :=
  ⟨A.stage,fun x u i => (A.correct x u i).trans (hv x i), A.gates.trans hg,
    A.regs.trans hq, A.words.trans hr, A.depth.trans hd⟩

/-- Sequential composition adds all four costs. -/
def seq (B : Op n k l h y e f s g) :
    Box n k m h (fun x => y (v x)) (a+e) (b+f) (r+s) (d+g) := by
  refine ⟨A.stage.seq B.stage, ?_, congrArg₂ (· + ·) A.gates B.gates,
    congrArg₂ (· + ·) A.regs B.regs, congrArg₂ (· + ·) A.words B.words,
    congrArg₂ (· + ·) A.depth B.depth⟩
  intro x u i
  let z := splitTape A.stage.r B.stage.r u
  exact (B.correct (A.stage.run x z.1) z.2 i).trans
    (congrArg (fun t => y t i) (funext (A.correct x z.1)))

/-- Expose a pair of words from two branches at a common depth. -/
def pair {v w : Data n k (Fin m) → Fin 1 → BitVec k}
    (L : Box n k m 1 v a b r d) (R : Box n k m 1 w e f s d) :
    Box n k m 2 (fun x => ![v x 0,w x 0]) (a+e) (b+f) (r+s) d := by
  let sel := fun i : Fin 2 => if i = 0 then Sum.inl (0 : Fin 1) else Sum.inr (0 : Fin 1)
  refine ⟨L.stage.fork R.stage sel (L.depth.trans R.depth.symm), ?_,
    congrArg₂ (· + ·) L.gates R.gates, congrArg₂ (· + ·) L.regs R.regs,
    congrArg₂ (· + ·) L.words R.words, L.depth⟩
  intro x u i
  let z := splitTape L.stage.r R.stage.r u
  fin_cases i
  · exact L.correct x z.1 0
  · exact R.correct x z.2 0

/-- Two wires with arbitrary fan-out, including identical selectors. -/
def select (n k : ℕ) (i j : Fin m) : Op n k m 2 (fun x => ![x i,x j]) 0 0 0 0 where
  stage := {
    toModel := {
      r := 0, g := 0, q := 0, d := 0
      run := fun x _ u => x (![i,j] u)
      Lab := Fin n, need := id, out := id, index := fun _ => rfl
      view := fun _ _ _ _ _ => True
      raw := fun u => u.elim0 }
    sim := fun P _ _ => ⟨P,le_rfl,fun _ hi => Finset.mem_union_right _ hi,
      fun _ _ _ => ⟨Equiv.refl _,fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩⟩
    build := fun p _ _ _ _ _ inputs _ _ =>
      stay p fun u l => (inputs (![i,j] u) l).use fun _ _ e => e.1 }
  correct := by intro x t u; fin_cases u <;> rfl
  gates := rfl
  regs := rfl
  words := rfl
  depth := rfl

/-- Delay a selected sharing, with one register per share and stage. -/
def delay (n k : ℕ) (i : Fin m) (d : ℕ) : Op n k m 1 (fun x _ => x i) (n*d) (n*d) 0 d :=
  ⟨localStage d d d (fun x => x i) (fun _ _ _ _ _ hd _ p => delayPin (p i) d hd),
   fun _ _ _ => rfl,rfl,rfl,rfl,rfl⟩

/-- One left shift per share. -/
def shift (n k : ℕ) (i : Fin m) (b : ℕ) : Op n k m 1 (fun x _ => x i <<< b) n 0 0 0 :=
  ⟨localStage 1 0 0 (fun x j => x i j <<< b) (fun _ _ _ _ _ _ hs p => shl b hs (p i)),
    fun x _ _ => xorSum_map (· <<< b) (by simp) (fun _ _ => BitVec.shiftLeft_xor_distrib ..)
      (x i), Nat.mul_one _, Nat.mul_zero _,rfl,rfl⟩

/-- One XOR per share. -/
def xor (n k : ℕ) : Op n k 2 1 (fun x _ => x 0 ^^^ x 1) n 0 0 0 :=
  ⟨localStage 1 0 0 (fun x j => x 0 j ^^^ x 1 j) (fun _ z _ _ _ _ hs p => by
    let t := binary .xor hs (p 0) (p 1)
    exact t.give (t.result.cast (fun _ => rfl) (max_self z))),
    fun x _ _ => xorSum_xor (x 0) (x 1),Nat.mul_one _,Nat.mul_zero _,rfl,rfl⟩

/-- A word product with both inputs at the same depth. -/
def product (n k : ℕ) : Op n k 2 1 (fun x _ => x 0 &&& x 1)
    (n * (5 + 9 * (n - 1))) (n * (3 + 4 * (n - 1))) (Product.pairs n) 2 :=
  ⟨Product.stage n k,fun x r _ => Product.total x r,rfl,rfl,rfl,rfl⟩

/-- The counts come from the emitted program. -/
theorem cost (hl : 0 < l) (hn : n = 0 → a = 0) :
    A.stage.circuit.size = a ∧ A.stage.circuit.regCount = b ∧ A.stage.circuit.randCount = r ∧
    A.stage.circuit.depth regCost = if n = 0 then 0 else d := by
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  have h := A.stage.cost (fun h => A.gates.trans (hn h))
  rwa [A.gates,A.regs,A.words,A.depth] at h

end Box
end Masking.PINIMixed.Pipeline
