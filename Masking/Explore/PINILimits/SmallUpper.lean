/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.TwoShare
public import Masking.Explore.PINIConv.LogA2B
meta import Lean.Elab.Tactic

/-!
# A three-bit A2B with fifteen gates

Let s be twice the random word and t twice the word masked by the
generate bits. The two additions include the same-index products.
Two shifted cross products complete the carry into the top bit.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv Cslib.Circuits

/-- A and B occupy ports zero and one. Port two is a random word. -/
def fifteenBody : BuildM (wordSignature 3) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let u ← Word.and a (← Word.xor b r)
  let v ← Word.and r (← Word.not a)
  let m ← Word.xor u v
  let s ← Word.shl r 1
  let t ← Word.shl m 1
  let p ← Word.add a s
  let q ← Word.add b t
  let c ← Word.and a t
  let d ← Word.and b s
  let e ← Word.shl c 1
  let f ← Word.shl d 1
  let x ← Word.xor p e
  let y ← Word.xor q f
  pure [[x,y]]

/-- A two-share three-bit A2B with a masked generate word. -/
def fifteen : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 fifteenBody

namespace Fifteen

private abbrev B := BitVec 3
private abbrev T := Ternary 3

private def mask (a b r : B) := (a &&& (b ^^^ r)) ^^^ (r &&& ~~~a)

private def first (a b r : B) :=
  (a + (r <<< 1)) ^^^ ((a &&& (mask a b r <<< 1)) <<< 1)

private def second (a b r : B) :=
  (b + (mask a b r <<< 1)) ^^^ ((b &&& (r <<< 1)) <<< 1)

private theorem decode : ∀ a b r, first a b r ^^^ second a b r = a + b := by decide +kernel

private theorem mask_perm : ∀ a b, Function.Bijective (mask a b) := by
  intro a b
  apply Finite.injective_iff_bijective.mp
  revert a b
  unfold Function.Injective
  decide +kernel

private def perm (f : T) (a b r : B) := (f a b r >>> 1) ^^^ (r &&& 4)

private theorem first_loc : Loc {0} first := by
  have inj : ∀ a b, Function.Injective (perm first a b) := by
    unfold Function.Injective
    decide +kernel
  have he : first = fun a b r => (a &&& 1) ^^^ (perm first a b r <<< 1) := by
    funext a b r
    revert a b r
    decide +kernel
  rw [he]
  exact loc_first (fun a z => (a &&& 1) ^^^ (z <<< 1)) _
    (fun a b => Finite.injective_iff_bijective.mp (inj a b))

private theorem second_loc : Loc {1} second := by
  have inj : ∀ a b, Function.Injective (perm second a b) := by
    unfold Function.Injective
    decide +kernel
  have he : second = fun a b r => (b &&& 1) ^^^ (perm second a b r <<< 1) := by
    funext a b r
    revert a b r
    decide +kernel
  rw [he]
  exact loc_second (fun b z => (b &&& 1) ^^^ (z <<< 1)) _
    (fun a b => Finite.injective_iff_bijective.mp (inj a b))

private abbrev Local (f : T) := ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f

private def left {f : T} (h : Loc {0} f) : {f : T // Local f} := ⟨f,{0},by simp,h⟩
private def right {f : T} (h : Loc {1} f) : {f : T // Local f} := ⟨f,{1},by simp,h⟩

private def table : List {f : T // Local f} :=
  [left (loc_fst (fun a _ => a)), right (loc_snd (fun b _ => b)),
   left (loc_fst (fun _ r => r)), right (loc_snd (fun b r => b ^^^ r)),
   left (loc_first (· &&& ·) (fun _ b r => b ^^^ r) (fun _ b => xor_left_bijective b)),
   left (loc_fst (fun a _ => ~~~a)), left (loc_fst (fun a r => r &&& ~~~a)),
   left (loc_first (fun _ z => z) mask mask_perm),
   left (loc_fst (fun _ r => r <<< 1)),
   left (loc_first (fun _ z => z <<< 1) mask mask_perm),
   left (loc_fst (fun a r => a + (r <<< 1))),
   right (loc_second (fun b z => b + (z <<< 1)) mask mask_perm),
   left (loc_first (fun a z => a &&& (z <<< 1)) mask mask_perm),
   right (loc_snd (fun b r => b &&& (r <<< 1))),
   left (loc_first (fun a z => (a &&& (z <<< 1)) <<< 1) mask mask_perm),
   right (loc_snd (fun b r => (b &&& (r <<< 1)) <<< 1)),
   left first_loc, right second_loc]

private abbrev body := fifteenBody

private def wire (i : ℕ) : T := fun a b r => Word.valAt body.run'.2 (triple a b r) i

private theorem table_eq : List.ofFn (fun i : Fin 18 => wire i) = table.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem at_first : wire 16 = first := by
  have e := congrArg (fun xs => xs[16]?) table_eq
  exact Option.some.inj e

private theorem at_second : wire 17 = second := by
  have e := congrArg (fun xs => xs[17]?) table_eq
  exact Option.some.inj e

private theorem wires : WireLoc body.run'.2 := by
  intro i hi
  change i < 18 at hi
  have h : wire i ∈ table.map Subtype.val := by
    rw [← table_eq, List.mem_ofFn]
    exact ⟨⟨i,hi⟩, rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show Local (wire i) from hf ▸ f.property)

private theorem ports : body.run'.1 = [[16,17]] := by rfl

end Fifteen

open Fifteen

/-- The three-bit circuit implements A2B and satisfies first-order PINI. -/
theorem fifteen_isPINIA2B : IsPINIA2B fifteen := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 body (by decide), ?_,
    isPINI_one_of_loc body (run_pair body ports) wires ?_ ?_⟩
  · unfold fifteen
    intro x r i
    change Fin 1 → BitVec 3 at r
    rw [Subsingleton.elim i 0]
    change xorSum (((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp 3)).output x r 0)
      = ∑ j, x 0 j
    refine (congrArg xorSum (output_eq_valAt body (run_pair body ports) x r)).trans ?_
    rw [xorSum_two, Fin.sum_univ_two]
    change wire 16 (x 0 0) (x 0 1) (r 0) ^^^ wire 17 (x 0 0) (x 0 1) (r 0) = _
    rw [at_first, at_second, decode]
  · change Loc {0} (wire 16)
    rw [at_first]
    exact first_loc
  · change Loc {1} (wire 17)
    rw [at_second]
    exact second_loc

/-- The builder uses fifteen gates and one random word. -/
theorem fifteen_cost : fifteen.size = 15 ∧ fifteen.randCount = 1 :=
  ⟨rfl, rfl⟩

/-- At width three the gate minimum is at most fifteen, with a witness
that uses just one random word. -/
theorem piniA2BGateComplexity_three_le : piniA2BGateComplexity 3 ≤ 15 := by
  have h := minCost_le (cost := fun c : A2BCircuit 3 => c.size) fifteen_isPINIA2B
  rw [fifteen_cost.1] at h
  exact h

end Masking.PINILimits
