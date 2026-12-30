/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Carry
public import Masking.Explore.PINILimits.Cells
import Masking.LowerBounds.Refresh.FixedProgram
import Mathlib.Tactic.FinCases
meta import Lean.Elab.Tactic

/-!
# Two random words at width three

The first layer passes the original share and a middle-bit correction
to the second layer at the same index. Each translation check involves
only a single cell. The two layers have independent tapes.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Carry

open Layers

private abbrev B := BitVec 3

private def mid (x : B) : B := (x <<< 2) >>> 1

private def pad (high : Bool) (i : Fin 3) (r : B) : B :=
  let a := if high then r <<< 2 else mid r
  let b := r &&& (if high then 4 else 2)
  ![a,b,a ^^^ b] i

private def mask (high : Bool) (i : Fin 3) (r : B) : Bool := pad high i r != 0

private def bit (high b : Bool) : B := if b then (if high then 4 else 2) else 0

private theorem pad_eq : ∀ t i r, pad t i r = bit t (mask t i r) := by decide +kernel

private theorem indep (t : Bool) : Independent (mask t) := by
  have h : ∀ z, ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool, ∃ q : B, ∀ r,
      mask z i (r ^^^ q) = (mask z i r ^^ a) ∧ mask z j (r ^^^ q) = (mask z j r ^^ b) := by
    decide +kernel
  intro i j hij a b
  obtain ⟨q,hq⟩ := h t i j hij a b
  exact ⟨Function.Involutive.toPerm (fun r => r ^^^ q)
    (fun r => (show ∀ s t : B, s ^^^ t ^^^ t = s by decide) r q),hq⟩

private def mulGate (n : Fin 5) (r a b : B) : B :=
  let u := r ^^^ b
  let v := u &&& a
  let w := r &&& (~~~a)
  ![u,v,~~~a,w,v ^^^ w] n

private def low (n : Fin 5) (x y r : B) := mulGate n r (mid x) (mid y)

private theorem low_ok : ∀ n, Translates 0 (bit false) (low n) := by
  unfold Translates
  decide +kernel

private abbrev Info := B × {a : B // a = 0 ∨ a = 2}

private def info (x y : B) (i : Fin 3) (r : B) : Info :=
  (x, ⟨low 4 x y (pad false i r), by
    have h : ∀ a b j t, low 4 a b (pad false j t) = 0 ∨ low 4 a b (pad false j t) = 2 := by
      decide +kernel
    exact h x y i r⟩)

private def view (i : Fin 3) (x : Fin 3 → B) (r : B) := info (x i) (x (i+1)) i r

private theorem first : Valid (V := B) (Probe (mask false)) view := by
  apply valid_cells (indep false)
  intro i
  have hm : ∀ a b t, low 4 a b (bit false t) = 0 ∨ low 4 a b (bit false t) = 2 := by
    decide +kernel
  choose s hs using (show ∀ a b, ∃ t : Bool, ∀ q,
    low 4 a b (bit false q) = low 4 a 0 (bit false (q ^^ t)) from low_ok 4)
  refine ⟨s,fun a t => (a,⟨low 4 a 0 (bit false t),hm a 0 t⟩),fun x r => ?_⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  change low 4 (x i) (x (i+1)) (pad false i r) = _
  rw [pad_eq]
  exact hs _ _ _

private def corr (x : Info) : B := x.2.val <<< 1

private def midBit (x : Info) : B := (x.1 <<< 1) &&& 4

private def arithmetic (d : Bool) (x : Info) : B :=
  if d then midBit x else midBit x ^^^ corr x

private def upper (d : Bool) (n : Fin 13) (x y : Info) (r : B) :=
  let a := arithmetic d x
  let b := arithmetic (!d) x
  let u := mulGate 4 r b (arithmetic d y)
  let v := mulGate 4 u a (corr y)
  let w := a &&& corr x
  if h : n.val < 5 then mulGate ⟨n.val,h⟩ r b (arithmetic d y)
  else if h' : n.val < 10 then mulGate ⟨n.val - 5, by omega⟩ u a (corr y)
  else if n.val = 10 then w
  else if n.val = 11 then v ^^^ w
  else (x.1 ^^^ x.2.val) ^^^ (v ^^^ w)

private def zeroInfo : Info := (0,⟨0,.inl rfl⟩)

private theorem upper_ok : ∀ d n, Translates zeroInfo (bit true) (upper d n) := by
  unfold Translates
  decide +kernel

private def answer (d : Bool) (i : Fin 3) (x : Fin 3 → Info) (s : B) :=
  upper d 12 (x i) (x (i+1)) (pad true i s)

private theorem second (d : Bool) : Valid (V := B) (Probe (mask true)) (answer d) :=
  valid_cells (indep true) fun i => cell_of_translates (upper_ok d 12) i (pad true) (pad_eq true)

private abbrev Trace := (Fin 3 → B) → B × B → B

private abbrev Allowed (f : Trace) := Both (Probe (mask false)) view (Probe (mask true)) f

private abbrev Entry := {f : Trace // Allowed f}

private def start {f : (Fin 3 → B) → B → B} (h : Probe (mask false) f) : Entry :=
  ⟨early f,.inl ⟨f,h,rfl⟩⟩

private def finish {f : (Fin 3 → Info) → B → B} (h : Probe (mask true) f) : Entry :=
  ⟨late view f,.inr ⟨f,h,rfl⟩⟩

private def initial (b : B → B) : Entry := start (raw _ b)

private def own (i : Fin 3) (b : B → B) : Entry := start (localInput _ i b)

private def later (i : Fin 3) (b : Info → B) : Entry := finish (localInput _ i b)

private def lowEntry (i : Fin 3) (n : Fin 5) : Entry :=
  start (.inr ⟨i,cell_of_translates (low_ok n) i (pad false) (pad_eq false)⟩)

private def highEntry (d : Bool) (i : Fin 3) (n : Fin 13) : Entry :=
  finish (.inr ⟨i,cell_of_translates (upper_ok d n) i (pad true) (pad_eq true)⟩)

private def cells (f : Fin 3 → Entry) := [f 0, f 1, f 2]

private def upperList (d : Bool) (i : Fin 3) : List Entry :=
  let u := highEntry d i
  [u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11]

private def table (d : Bool) : List Entry :=
  [initial (· <<< 2), initial (pad false 0), initial (fun _ => 2), initial (pad false 1),
    initial (pad false 2)] ++
  [own 0 (· <<< 2), own 0 mid, own 1 (· <<< 2), own 1 mid, own 2 (· <<< 2), own 2 mid] ++
  List.ofFn (lowEntry 0) ++ List.ofFn (lowEntry 1) ++ List.ofFn (lowEntry 2) ++
  cells (fun i => later i (fun x => x.1 ^^^ x.2.val)) ++ cells (fun i => later i corr) ++
  [initial (fun _ => 4)] ++
  [own 0 (· <<< 1), later 0 midBit, own 1 (· <<< 1), later 1 midBit,
    own 2 (· <<< 1), later 2 midBit] ++
  cells (fun i => later i (fun x => midBit x ^^^ corr x)) ++
  cells (fun i => finish (raw _ (pad true i))) ++
  upperList d 0 ++ upperList d 1 ++ upperList d 2 ++ cells (fun i => highEntry d i 12)

private def tape : B × B ≃ (Fin 2 → B) := (finTwoArrowEquiv B).symm

private abbrev G (d : Bool) := (cycleThree d).toGadget (wordInterp 3)

-- Give the kernel the reflexivity term directly for each large definitional equality.
private theorem table_eq (d : Bool) :
    List.ofFn (fun i : Fin (cycleThree d).size => value (G d) tape (some (.gate i))) =
      (table d).map Subtype.val := by
  cases d
  all_goals
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem wires (d : Bool) : ∀ w, Allowed (value (G d) tape w) := by
  rintro (_ | (i | j))
  · exact (initial (fun _ => 0)).property
  · change Fin 5 at i
    fin_cases i
    · exact (own 0 id).property
    · exact (own 1 id).property
    · exact (own 2 id).property
    · exact (initial id).property
    · exact (finish (raw _ id)).property
  · have h : value (G d) tape (some (.gate j)) ∈ (table d).map Subtype.val := by
      rw [← table_eq, List.mem_ofFn]
      exact ⟨j,rfl⟩
    obtain ⟨f,_,e⟩ := List.mem_map.mp h
    exact e ▸ f.property

private def result (d : Bool) (i : Fin 3) : Trace := late view (answer d i)

private theorem output (d : Bool) (i : Fin 3) :
    value (G d) tape ((G d).out 0 i) = result d i := by
  cases d <;> fin_cases i
  all_goals
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem secure (d : Bool) : IsPINI (G d) 2 :=
  (first.comp (second d)).isPINI _ tape (wires d) (output d)

private def decode (d : Bool) (a b c : B) := if d then a ^^^ (b ^^^ c) else a + (b + c)

private theorem cancel : ∀ d a b c s,
    decode d (a ^^^ pad true 0 s) (b ^^^ pad true 1 s) (c ^^^ pad true 2 s) =
      decode d a b c := by decide +kernel

private theorem masked : ∀ d x y s, upper d 12 x y s = upper d 12 x y 0 ^^^ s := by
  decide +kernel

private theorem strip (d : Bool) (i : Fin 3) (x : Fin 3 → B) (r s : B) :
    result d i x (r,s) = result d i x (r,0) ^^^ pad true i s := by
  have hz : ∀ j, pad true j 0 = 0 := by decide
  unfold result late answer
  dsimp only
  rw [hz, masked d _ _ (pad true i s)]

private def total (d : Bool) (x y z : Info) : B :=
  decode d (upper d 12 x y 0) (upper d 12 y z 0) (upper d 12 z x 0)

private abbrev Row (a : B) :=
  ∀ (d : Bool) (b c r : B),
    total d (info a b 0 r) (info b c 1 r) (info c a 2 r) = decode (!d) a b c

private theorem row0 : Row 0 := by decide +kernel
private theorem row1 : Row 1 := by decide +kernel
private theorem row2 : Row 2 := by decide +kernel
private theorem row3 : Row 3 := by decide +kernel
private theorem row4 : Row 4 := by decide +kernel
private theorem row5 : Row 5 := by decide +kernel
private theorem row6 : Row 6 := by decide +kernel
private theorem row7 : Row 7 := by decide +kernel

private theorem base (a : B) : Row a := by
  obtain ⟨i,rfl⟩ := BitVec.equivFin.symm.surjective a
  change Fin 8 at i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

private theorem correct (d : Bool) (x : Fin 1 → Fin 3 → B) (ρ : Fin 2 → B) :
    let y := (G d).output x ρ 0
    decode d (y 0) (y 1) (y 2) = decode (!d) (x 0 0) (x 0 1) (x 0 2) := by
  obtain ⟨⟨r,s⟩,rfl⟩ := tape.surjective ρ
  have out (i : Fin 3) : (G d).output x (tape (r,s)) 0 i =
      result d i (x 0) (r,0) ^^^ pad true i s := by
    have e := congrFun (congrFun (output d i) (x 0)) (r,s)
    unfold value at e
    rw [show (fun _ : Fin 1 => x 0) = x from
      funext fun j => congrArg x (Subsingleton.elim 0 j)] at e
    exact e.trans (strip d i (x 0) r s)
  dsimp only
  rw [out,out,out,cancel]
  have hz : ∀ j, pad true j 0 = 0 := by decide
  simp only [result,late,answer,hz]
  exact base (x 0 0) d (x 0 1) (x 0 2) r

private theorem sum (x : Fin 3 → B) : ∑ i, x i = x 0 + (x 1 + x 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

end Carry

/-- The builder accepts the circuit in each direction. -/
theorem cycleThree_buildOk (d : Bool) :
    MaskedCircuit.buildOk 1 3 3 1 2 (Carry.body d) = true := by cases d <;> decide +kernel

/-- The circuit has a wire at each output position. -/
theorem cycleThree_wellFormed (d : Bool) : (cycleThree d).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cycleThree_buildOk d)

/-- The two layers and the return of the corrected shares use 84 gates. -/
theorem cycleThree_size (d : Bool) : (cycleThree d).size = 84 := by
  cases d <;> decide +kernel

/-- Each layer uses one random word. -/
theorem cycleThree_randCount (d : Bool) : (cycleThree d).randCount = 2 := rfl

/-- The two layers satisfy order-two PINI together. -/
theorem cycleThree_isPINI (d : Bool) : IsPINI ((cycleThree d).toGadget (wordInterp 3)) 2 :=
  Carry.secure d

/-- The three-share circuit in the Boolean to arithmetic direction. -/
theorem cycleThree_implements_b2a :
    Implements ((cycleThree false).toGadget (wordInterp 3)) (xorEncoding 3 3)
      (addEncoding 3 (BitVec 3)) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  simp only [xorEncoding, addEncoding, FixedProgram.xorSum_three, Carry.sum]
  exact Carry.correct false x r

/-- The three-share circuit in the arithmetic to Boolean direction. -/
theorem cycleThree_implements_a2b :
    Implements ((cycleThree true).toGadget (wordInterp 3)) (addEncoding 3 (BitVec 3))
      (xorEncoding 3 3) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  simp only [xorEncoding, addEncoding, FixedProgram.xorSum_three, Carry.sum]
  exact Carry.correct true x r

/-- Two random words are necessary and sufficient at width three for three-share 2-PINI B2A. -/
theorem isLeast_randCount_isPINI_b2a_three_three :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 3) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 3)) (xorEncoding 3 3)
        (addEncoding 3 (BitVec 3)) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 3)) 2 ∧
        c.randCount = m} 2 := by
  refine ⟨⟨cycleThree false, cycleThree_wellFormed _, cycleThree_implements_b2a,
    cycleThree_isPINI _, rfl⟩, ?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact le_randCount_of_isPINI_b2a (n := 2) (by decide) c hc h

/-- Two random words are necessary and sufficient at width three for three-share 2-PINI A2B. -/
theorem isLeast_randCount_isPINI_a2b_three_three :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 3) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 3)) (addEncoding 3 (BitVec 3))
        (xorEncoding 3 3) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 3)) 2 ∧
        c.randCount = m} 2 := by
  refine ⟨⟨cycleThree true, cycleThree_wellFormed _, cycleThree_implements_a2b,
    cycleThree_isPINI _, rfl⟩, ?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact le_randCount_of_isPINI_a2b (n := 2) (by decide) c hc h

open Carry in
/-- Each three-bit cycle preserves the low bit of every input share. -/
theorem cycleThree_par (d : Bool) (x : Fin 1 → Fin 3 → BitVec 3)
    (r : Fin 2 → BitVec 3) (i : Fin 3) :
    par (((cycleThree d).toGadget (wordInterp 3)).output x r 0 i) = par (x 0 i) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := tape.surjective r
  have e := congrFun (congrFun (output d i) (x 0)) (u,v)
  unfold Layers.value at e
  rw [show (fun _ : Fin 1 => x 0) = x from
    funext fun j => congrArg x (Subsingleton.elim 0 j)] at e
  have p : ∀ (b : Bool) (a c : Info) (z : Bool),
      par (upper b 12 a c (bit true z)) = par a.1 := by decide +kernel
  refine (congrArg par e).trans ?_
  simp only [result,Layers.late,answer,pad_eq true]
  exact p _ _ _ _

end Masking.PINILimits
