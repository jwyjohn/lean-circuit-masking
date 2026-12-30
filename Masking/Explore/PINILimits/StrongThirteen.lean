/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OneCount
meta import Lean.Elab.Tactic

/-!
# A three-bit SNI conversion with thirteen gates

Shift the two inputs before the selector. Its output t and the
random word r differ by the shifted generate word. Each output
uses one mask in an XOR and a subtraction, then adds the other mask.
The random low bit survives in both outputs.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv PINIJoined

/-- Shift both input shares, apply the masked selector and form both outputs. -/
def strongThirteenBody : BuildM (wordSignature 3) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let a ← Word.shl 0 1
  let b ← Word.shl 1 1
  let u ← Word.and a (← Word.xor b r)
  let v ← Word.and r (← Word.not a)
  let t ← Word.xor u v
  let x ← Word.add (← Word.sub (← Word.xor 0 t) t) r
  let y ← Word.add (← Word.sub (← Word.xor 1 r) r) t
  pure [[x,y]]

/-- A two-share three-bit A2B with one random word. -/
def strongThirteen : A2BCircuit 3 := MaskedCircuit.build 1 2 2 1 1 strongThirteenBody

namespace StrongThirteen

private abbrev B := BitVec 3
private abbrev T := Ternary 3

private def sh (x : B) := x <<< 1
private def mask (a b r : B) := (sh a &&& (sh b ^^^ r)) ^^^ (r &&& ~~~(sh a))
private def part (a r : B) := (a ^^^ r) - r
private def first (a b r : B) := part a (mask a b r) + r
private def second (a b r : B) := part b r + mask a b r

private theorem mask_perm (a b : B) : Function.Bijective (mask a b) := by
  have e : ∀ x y r, mask x y r = sh (x &&& y) ^^^ r := by decide +kernel
  rw [show mask a b = _ from funext (e a b)]
  exact xor_left_bijective _

private theorem correct : ∀ a b r, first a b r ^^^ second a b r = a+b := by decide +kernel

private theorem first_perm (a b : B) : Function.Bijective (first a b) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(by decide +kernel : ∀ x y, Function.Injective (first x y)) a b,rfl⟩

private theorem second_perm (a b : B) : Function.Bijective (second a b) := by
  have e : second a b = (fun z => (a+b) ^^^ z) ∘ first a b := by
    funext r
    rw [Function.comp_apply,← correct a b r,BitVec.xor_comm (first a b r),
      BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [e]
  exact (xor_left_bijective _).comp (first_perm a b)

private abbrev Local (f : T) := ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f
private def left {f : T} (h : Loc {0} f) : {f : T // Local f} := ⟨f,{0},by simp,h⟩
private def right {f : T} (h : Loc {1} f) : {f : T // Local f} := ⟨f,{1},by simp,h⟩

private def wires : List {f : T // Local f} :=
  [left (loc_fst (fun a _ => a)),right (loc_snd (fun b _ => b)),
   left (loc_fst (fun _ r => r)),left (loc_fst (fun a _ => sh a)),
   right (loc_snd (fun b _ => sh b)),right (loc_snd (fun b r => sh b ^^^ r)),
   left (loc_first (fun a z => sh a &&& z) (fun _ b r => sh b ^^^ r)
     (fun _ b => xor_left_bijective (sh b))),
   left (loc_fst (fun a _ => ~~~(sh a))),left (loc_fst (fun a r => r &&& ~~~(sh a))),
   left (loc_first (fun _ z => z) mask mask_perm),
   left (loc_first (· ^^^ ·) mask mask_perm),left (loc_first part mask mask_perm),
   left (loc_first (fun _ z => z) first first_perm),
   right (loc_snd (· ^^^ ·)),right (loc_snd part),
   right (loc_second (fun _ z => z) second second_perm)]

private def wire (i : ℕ) : T := fun a b r => Word.valAt strongThirteenBody.run'.2 (triple a b r) i

private theorem table : List.ofFn (fun i : Fin 16 => wire i) = wires.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem local_wires : WireLoc strongThirteenBody.run'.2 := by
  intro i hi
  change i < 16 at hi
  have h : wire i ∈ wires.map Subtype.val := by
    rw [← table,List.mem_ofFn]
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show Local (wire i) from hf ▸ f.property)

private theorem at_first : wire 12 = first :=
  Option.some.inj (congrArg (fun xs => xs[12]?) table)

private theorem at_second : wire 15 = second :=
  Option.some.inj (congrArg (fun xs => xs[15]?) table)

private theorem ports : strongThirteenBody.run'.1 = [[12,15]] := rfl

end StrongThirteen

open StrongThirteen

/-- Both output shares have their prescribed simulation index. -/
theorem strongThirteen_isPINIA2B : IsPINIA2B strongThirteen := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 strongThirteenBody (by decide),?_,
    isPINI_one_of_loc strongThirteenBody (run_pair strongThirteenBody ports) local_wires ?_ ?_⟩
  · intro x r i
    change Fin 1 → BitVec 3 at r
    rw [Subsingleton.elim i 0]
    refine (congrArg xorSum (output_eq_valAt strongThirteenBody
      (run_pair strongThirteenBody ports) x r)).trans ?_
    change xorSum _ = ∑ j, x 0 j
    rw [xorSum_two,Fin.sum_univ_two]
    change wire 12 (x 0 0) (x 0 1) (r 0) ^^^ wire 15 (x 0 0) (x 0 1) (r 0) = _
    rw [at_first,at_second,correct]
  · change Loc {0} (wire 12)
    rw [at_first]
    exact loc_first (fun _ z => z) first first_perm
  · change Loc {1} (wire 15)
    rw [at_second]
    exact loc_second (fun _ z => z) second second_perm

/-- On zero input the second output equals the tape word. -/
theorem strongThirteen_zero (r : Fin 1 → BitVec 3) :
    (strongThirteen.toGadget (wordInterp 3)).output 0 r 0 1 = r 0 := by
  have e := output_eq_valAt strongThirteenBody (run_pair strongThirteenBody ports) 0 r
  refine (congrFun e 1).trans ?_
  change wire 15 0 0 (r 0) = _
  rw [at_second]
  exact (by decide : ∀ z, second 0 0 z = z) _

/-- The two zero-input counts agree, giving strong non-interference at order one. -/
theorem strongThirteen_isSNI : IsSNI (strongThirteen.toGadget (wordInterp 3)) 1 := by
  obtain ⟨_,hc,hp⟩ := strongThirteen_isPINIA2B
  apply (isSNI_one_iff_balanced_a2b (by decide) hc hp).mpr
  have hr : Fintype.card (Fin strongThirteen.randCount → BitVec 3) = 2^3 := by
    rw [Fintype.card_fun,card_word,Fintype.card_fin]
    rfl
  apply (balanced_iff_reaches (by decide) hr (evenInvariant_outputs_a2b hc hp 0)).mpr
  exact ⟨⟨0,strongThirteen_zero 0⟩,⟨fun _ => 1,strongThirteen_zero _⟩⟩

/-- The thirteen-gate circuit is a correct first-order SNI A2B circuit. -/
theorem strongThirteen_isSNIA2B : IsSNIA2B strongThirteen :=
  ⟨strongThirteen_isPINIA2B.1,strongThirteen_isPINIA2B.2.1,strongThirteen_isSNI⟩

/-- The exact cost is thirteen gates and one random word. -/
theorem strongThirteen_cost : strongThirteen.size = 13 ∧ strongThirteen.randCount = 1 :=
  ⟨rfl,rfl⟩

/-- The order-one SNI gate minimum at width three is at most thirteen. -/
theorem sniA2BGateComplexity_three_le_thirteen : sniA2BGateComplexity 3 ≤ 13 := by
  have le := minCost_le (cost := fun c : A2BCircuit 3 => c.size) strongThirteen_isSNIA2B
  rw [strongThirteen_cost.1] at le
  exact le

end Masking.PINILimits
