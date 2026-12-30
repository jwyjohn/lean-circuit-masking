/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.ArithmeticClass
public import Masking.Explore.PINIJoined.PairPaths

/-!
# Boolean operations in the two-share interval tree

Track the arithmetic count of every initial program in the stage compiler.
Register erasure preserves the count. The prefix loop has arbitrary length.
-/

@[expose] public section
namespace Masking.PINIJoined
open Cslib.Circuits PINIConv PINILimits PINIMixed A2BCostAlt Pipeline

variable {k n m l : ℕ}

namespace BooleanStage

private def count : {g : ℕ} → Program (regSignature (wordSignature k)) n g → ℕ
  | _, .empty => 0
  | _, .gate p ⟨.reg,_⟩ => count p
  | _, .gate p ⟨.gate op,_⟩ => count p + if arithmetic op then 1 else 0

private theorem erase {g : ℕ} (p : Program (regSignature (wordSignature k)) n g) :
    countOps (Erase.lower p).prog arithmetic = count p := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    obtain ⟨op,args⟩ := l
    cases op <;> simp only [count,Erase.lower,Erase.append,countOps_gate,ih]

private def Keeps {I O : Type} (F : Stage n k I O) : Prop :=
  ∀ (C : Context k) (p : Block C) d x a s h i t v,
    count (F.build p d x a s h i t v).next.prog = count p.prog

variable {O H U : Type}

private theorem seq {A : Stage n k (Fin m) (Fin l)} {B : Stage n k (Fin l) O}
    (ha : Keeps A) (hb : Keeps B) : Keeps (A.seq B) := by
  intro C p d x a s h i t v
  dsimp only [Stage.seq,Step.give,Step.follow,id]
  unfold Keeps at ha hb
  erw [hb,ha]

private theorem fork {A : Stage n k (Fin m) O} {B : Stage n k (Fin m) H}
    {sel : U → O ⊕ H} {eq : A.d = B.d}
    (ha : Keeps A) (hb : Keeps B) : Keeps (A.fork B sel eq) := by
  intro C p d x a s h i t v
  dsimp only [Stage.fork,Step.give,Step.follow,id]
  unfold Keeps at ha hb
  erw [hb,ha]

private theorem pair {a b c d e f g : ℕ} {v w : Data n k (Fin m) → Fin 1 → BitVec k}
    {A : Box n k m 1 v a b c d} {B : Box n k m 1 w e f g d}
    (ha : Keeps A.stage) (hb : Keeps B.stage) : Keeps (A.pair B).stage :=
  fork (eq := A.depth.trans B.depth.symm) ha hb

private theorem pin {C : Context k} {p : Block C} {v : C.Run → BitVec k}
    {d : ℕ} {s : Rel C} (x : Pin p v d s) (u : ℕ) (h : d+u ≤ C.limit) :
    count (delayPin x u h).next.prog = count p.prog := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih (by omega)

private theorem delay (j : Fin m) (u : ℕ) :
    Keeps (Box.delay 2 k j u).stage := by
  intro C p d x a s h i t v
  let b := delayPin (i j 0) u h
  exact (pin (b.keep (i j 1)) u h).trans (pin (i j 0) u h)

private theorem product : Keeps (Product.stage 2 k) := by
  intro C p d x a s h i t v
  rfl

private theorem off : Keeps (Product.offStage 2 k (by decide)) := by
  intro C p d x a s h i t v
  rfl

private theorem shifted (j : Fin 2) (u : ℕ) :
    Keeps (Prefix.shifted 2 k j u).stage := by
  have h : Keeps (Box.shift 2 k j (2^u)).stage := by intro C p d x a s h i t v; rfl
  exact seq (pair (delay (0 : Fin 2) 0) h) product

private theorem generate (u : ℕ) :
    Keeps (Prefix.generate 2 k u).stage := by
  have h : Keeps (Box.xor 2 k).stage := by intro C p d x a s h i t v; rfl
  exact seq (pair (delay (1 : Fin 2) 2) (shifted 1 u)) h

private theorem loop (u : ℕ) : Keeps (Prefix.loop 2 k u).stage := by
  induction u with
  | zero => intro C p d x a s h i t v; rfl
  | succ u ih => exact seq ih (pair (shifted 0 u) (generate u))

private theorem finish (u : ℕ) : Keeps (Prefix.finish 2 k u).stage := by
  have h : Keeps (Box.xor 2 k).stage := by intro C p d x a s h i t v; rfl
  have g : Keeps (Box.shift 2 k (0 : Fin 1) 1).stage := by intro C p d x a s h i t v; rfl
  have b : Keeps (((Prefix.loop 2 k u).seq (Prefix.generate 2 k u)).seq
      (Box.shift 2 k (0 : Fin 1) 1)).stage := seq (seq (loop u) (generate u)) g
  exact seq (pair (delay (0 : Fin 2) (2*u+2)) b) h

private theorem merge : Keeps (Merge.add k 1 1 (by decide)).stage := by
  have h : Keeps (Merge.expand 2 k 1) := by intro C p d x a s h i t v; rfl
  have b : Keeps (Merge.generate k 1 1 (by decide)).stage := seq h off
  exact seq (pair (delay (0 : Fin 1) 2) b) (finish (ksRounds k-1))

private theorem adjacent {A B : Stage 1 k (Fin 1) (Fin 1)}
    (a : A.Reflexive) (b : B.Reflexive) (hd : A.d = B.d)
    (ha : Keeps A) (hb : Keeps B) : Keeps (A.adjacent B a b hd) := by
  intro C p d x z s h i t v
  dsimp only [Stage.adjacent,Step.give,Step.follow]
  unfold Keeps at ha hb
  erw [hb,ha]

private theorem small (k : ℕ) :
    (Interval.convert 2 k (0 : Fin 1)).box.stage =
      (Interval.build k (0 : Fin 1) 1 2 (by unfold Interval.Fits; decide)).box.stage := by
  rw [Interval.convert,dite_eq_right (by decide : 2 ≠ 0)]
  have e : Nat.clog 2 2 = 1 := by decide
  generalize_proofs _ a
  revert a
  rw [e]
  intro
  rfl

private theorem plan_eq (k : ℕ) :
    let L := Interval.build k (0 : Fin 1) 0 1 (by unfold Interval.Fits; decide)
    Interval.build k (0 : Fin 1) 1 2 (by unfold Interval.Fits; decide) =
      Interval.join (l := 1) (r := 1) (h := 0) (by unfold Interval.Fits; decide)
        (by unfold Interval.Fits; decide) (by decide) (by decide) L L
        (Merge.add k 1 1 (by decide)) (Merge.add_refl _) := by
  rfl

private theorem step (k : ℕ) :
    let L := Interval.build k (0 : Fin 1) 0 1 (by unfold Interval.Fits; decide)
    (Interval.build k (0 : Fin 1) 1 2 (by unfold Interval.Fits; decide)).box.stage =
      (L.box.stage.adjacent L.box.stage L.refl L.refl rfl).seq
        (Merge.add k 1 1 (by decide)).stage := by
  dsimp only
  rw [plan_eq]
  dsimp only [Interval.join]

private theorem root : Keeps (Interval.convert 2 k (0 : Fin 1)).box.stage := by
  rw [small,step]
  let L := Interval.build k (0 : Fin 1) 0 1 (by unfold Interval.Fits; decide)
  have h : Keeps L.box.stage := by
    change Keeps (Box.delay 1 k (0 : Fin 1) (0*Prefix.addDepth k)).stage
    rw [Nat.zero_mul]
    intro C p d x a s h i t v
    rfl
  exact seq (adjacent L.refl L.refl rfl h h) merge

private theorem zero (F : Stage n k (Fin m) (Fin 1)) (h : Keeps F) :
    (eraseRegisters F.circuit).countOps arithmetic = 0 := by
  change countOps (Erase.lower F.layout.next.prog).prog arithmetic = 0
  rw [erase]
  dsimp only [Stage.layout]
  unfold Keeps at h
  erw [h]
  rfl

/-- At two shares the entire interval conversion uses Boolean gates. -/
theorem pair_count (k : ℕ) : (pairRecA2B 2 k).countOps arithmetic = 0 := by
  rw [pairRecA2B,robustRecA2B,Stage.indexedCircuit_eq]
  exact zero _ root

end BooleanStage

/-- The row bound reaches the two interval conversions at every width from two. -/
theorem pair_rows (hk : 2 ≤ k) :
    RowClass (pairRecA2B 2 k) ∧ RowClass (strongPairA2B 2 k) :=
  pair_rows_of_zero hk (BooleanStage.pair_count k)

/-- Every return in the family of 48 paths has the row bound at two shares. -/
theorem all_return_rows (hk : 2 ≤ k) {c : ConvCircuit 2 k} (hc : PairOutput c) :
    RowClass c := by
  rcases hc with h | rfl | rfl
  · exact (general_rows hk).2 c h
  · exact (pair_rows hk).1
  · exact (pair_rows hk).2

end Masking.PINIJoined
