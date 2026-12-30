/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.LogA2B
public import Masking.Explore.PINIConv.TwoShare
public import Masking.Security.MixedPINI.OneRand
meta import Lean.Elab.Tactic

/-!
# A shorter first carry at width four

The first carry of the one-word circuit uses the same AND twice in an
XOR expression. Cancel the two terms and retain the remaining wires.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv Cslib.Circuits

/-- A first carry with three gates followed by two ordinary carry steps. -/
def twentyThreeBody : BuildM (wordSignature 4) 3 (List (List WireId)) := do
  let r ← freshRand 2
  let t ← Word.shl r 1
  let x ← Word.xor r 1
  let u ← Word.and r x
  let p ← Word.xor t 0
  let g ← Word.xor r p
  let v ← Word.and g 1
  let b ← Word.xor u v
  let w ← Word.and t 0
  let ω ← Word.xor b w
  let h ← Word.and t 1
  let z ← Word.xor h b
  let t ← Word.shl z 1
  let t ← goubinA2BLoopM 0 1 ω 2 t
  let out ← Word.xor g t
  pure [[out,x]]

/-- The four-bit A2B circuit with one random word. -/
def twentyThree : A2BCircuit 4 := MaskedCircuit.build 1 2 2 1 1 twentyThreeBody

namespace FirstCarry

private abbrev B := BitVec 4
private abbrev X := Fin 1 → Fin 2 → B
private abbrev R := Fin 1 → B
private abbrev small := twentyThree.toGadget (wordInterp 4)
private abbrev large := (goubinA2BOneRand 4).toGadget (wordInterp 4)

private def keep (i : Fin 23) : Fin 25 :=
  ⟨if i.val < 10 then i.val else i.val + 2, by split <;> omega⟩

private def values (full : Bool) (a b r : B) : List B :=
  let t := r <<< 1
  let x := r ^^^ b
  let u := r &&& x
  let p := t ^^^ a
  let g := r ^^^ p
  let v := g &&& b
  let q := u ^^^ v
  let w := t &&& a
  let ω := q ^^^ w
  let h := t &&& b
  let z := if full then (h ^^^ ω) ^^^ w else h ^^^ q
  let s := z <<< 1
  let i := s &&& b
  let j := i ^^^ ω
  let m := s &&& a
  let l := j ^^^ m
  let d := l <<< 1
  let e := d &&& b
  let f := e ^^^ ω
  let y := d &&& a
  let o := f ^^^ y
  let c := o <<< 1
  [t,x,u,p,g,v,q,w,ω,h] ++ (if full then [h ^^^ ω,w] else []) ++
    [z,s,i,j,m,l,d,e,f,y,o,c,g ^^^ c]

private def row (full : Bool) (x : X) (r : R) (i : ℕ) :=
  (values full (x 0 0) (x 0 1) (r 0))[i]?.getD 0

private def entries (c : A2BCircuit 4) (full : Bool) (x : X) (r : R) (i : Fin c.size) :=
  row full x r i.val

private def check (c : A2BCircuit 4) (x : X) (r : Fin c.randCount → B) (v : Fin c.size → B) :=
  List.ofFn fun i => (c.program.lines i).eval (wordInterp 4) (c.inputVec x r) v

private theorem short_table (x : X) (r : R) :
    check twentyThree x r (entries twentyThree false x r) =
      List.ofFn (entries twentyThree false x r) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem full_table (x : X) (r : R) :
    check (goubinA2BOneRand 4) x r (entries (goubinA2BOneRand 4) true x r) =
      List.ofFn (entries (goubinA2BOneRand 4) true x r) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem same (x : X) (r : R) (i : Fin 23) :
    row false x r i = row true x r (keep i) := by
  have e (h q w : B) : (h ^^^ (q ^^^ w)) ^^^ w = h ^^^ q := by simp [BitVec.xor_assoc]
  simp only [row, values, Bool.false_eq_true, ↓reduceIte, e]
  fin_cases i <;> rfl

private theorem gate_value (c : A2BCircuit 4) (x : X) (r : Fin c.randCount → B)
    (v : Fin c.size → B) (h : check c x r v = List.ofFn v) (i : Fin c.size) :
    (c.toGadget (wordInterp 4)).wire (some (.gate i)) x r = v i :=
  congrFun (c.program.eq_eval_of_forall_lines_eval (wordInterp 4) (c.inputVec x r) v
    (fun j => congrFun (List.ofFn_injective h) j)).symm i

private theorem short_gate (x : X) (r : R) (i : Fin twentyThree.size) :
    (twentyThree.toGadget (wordInterp 4)).wire (some (.gate i)) x r = row false x r i :=
  gate_value twentyThree x r (entries twentyThree false x r) (short_table x r) i

private theorem full_gate (x : X) (r : R) (i : Fin (goubinA2BOneRand 4).size) :
    ((goubinA2BOneRand 4).toGadget (wordInterp 4)).wire (some (.gate i)) x r = row true x r i :=
  gate_value (goubinA2BOneRand 4) x r (entries (goubinA2BOneRand 4) true x r) (full_table x r) i

private theorem len : twentyThree.size = 23 := by decide +kernel
private theorem len' : (goubinA2BOneRand 4).size = 25 :=
  goubinA2BOneRand_size 4 (by decide)

private def idx (i : Fin 23) : Fin twentyThree.size := Fin.cast len.symm i
private def idx' (i : Fin 23) : Fin (goubinA2BOneRand 4).size := Fin.cast len'.symm (keep i)

private theorem between (x : X) (r : R) (i : Fin 23) :
    row false x r (idx i).val = row true x r (idx' i).val := by
  simp only [idx, idx', Fin.val_cast]
  exact same x r i

private theorem chain {a b c d : B} (p : a = b) (q : b = c) (s : d = c) : a = d :=
  p.trans (q.trans s.symm)

private theorem gates (i : Fin 23) (x : X) (r : R) :
    (twentyThree.toGadget (wordInterp 4)).wire (some (.gate (idx i))) x r =
    ((goubinA2BOneRand 4).toGadget (wordInterp 4)).wire (some (.gate (idx' i))) x r :=
  chain (short_gate x r (idx i)) (between x r i) (full_gate x r (idx' i))

private def port (j : Fin 2) : Fin 23 := if j = 0 then 22 else 1

private theorem short_ports : ∀ (l : Fin 1) (j : Fin 2),
    twentyThree.out l j = some (.gate (idx (port j))) := by decide +kernel

private theorem full_ports : ∀ (l : Fin 1) (j : Fin 2),
    (goubinA2BOneRand 4).out l j = some (.gate (idx' (port j))) := by decide +kernel

private theorem out (l : Fin 1) (j : Fin 2) (x : X) (r : R) :
    small.wire (small.out l j) x r = large.wire (large.out l j) x r := by
  unfold small large
  rw [MaskedCircuit.toGadget_out, MaskedCircuit.toGadget_out, short_ports, full_ports]
  exact gates _ _ _

private theorem transfer {U V : Type} [DecidableEq U] [DecidableEq V]
    (G : Gadget (Fin 1) (Fin 1) 2 2 B R U) (H : Gadget (Fin 1) (Fin 1) 2 2 B R V)
    (hw : ∀ u, ∃ v, ∀ x r, G.wire u x r = H.wire v x r)
    (ho : ∀ l j x r, G.wire (G.out l j) x r = H.wire (H.out l j) x r)
    (hs : IsSNI H 1)
    (hc : Implements H (addEncoding 2 B) (xorEncoding 2 4) fun s => s) :
    IsSNI G 1 ∧ Implements G (addEncoding 2 B) (xorEncoding 2 4) fun s => s := by
  obtain ⟨a,b⟩ := (isSNI_one_iff_wire _).mp hs
  have e (l j) : G.wire (G.out l j) = H.wire (H.out l j) :=
    funext fun x => funext (ho l j x)
  constructor
  · apply (isSNI_one_iff_wire _).mpr
    constructor
    · intro u
      obtain ⟨v,hv⟩ := hw u
      rw [show G.wire u = H.wire v from funext fun x => funext (hv x)]
      exact a v
    · intro l j
      rw [e]
      exact b l j
  · intro x r i
    have he : G.output x r i = H.output x r i := funext fun j => ho i j x r
    rw [he]
    exact hc x r i

private theorem input (p : BuildM (wordSignature 4) 3 (List (List WireId)))
    (x : X) (r : R) (i : Fin 3) :
    ((MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp 4)).wire (some (.input i)) x r =
    Word.inputs x r i := by
  change (MaskedCircuit.build 1 2 2 1 1 p).inputVec x r i = _
  simp only [MaskedCircuit.inputVec, MaskedCircuit.build, Word.inputs]
  cases stdSrc 1 2 1 i <;> rfl

private abbrev built (p : BuildM (wordSignature 4) 3 (List (List WireId))) :=
  (MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp 4)

private theorem wires (p q : BuildM (wordSignature 4) 3 (List (List WireId)))
    (f : Fin 23 → Fin p.run'.2.size) (g : Fin 23 → Fin q.run'.2.size)
    (hf : Function.Surjective f)
    (h : ∀ i (x : X) (r : R), (built p).wire (some (.gate (f i))) x r =
      (built q).wire (some (.gate (g i))) x r) :
    ∀ u, ∃ v, ∀ (x : X) (r : R), (built p).wire u x r = (built q).wire v x r := by
  rintro (_ | i | i)
  · exact ⟨none,fun _ _ => rfl⟩
  · exact ⟨some (.input i),fun x r => (input p x r i).trans (input q x r i).symm⟩
  · obtain ⟨j,rfl⟩ := hf i
    exact ⟨some (.gate (g j)),h j⟩

private theorem proved (p q : BuildM (wordSignature 4) 3 (List (List WireId)))
    (f : Fin 23 → Fin p.run'.2.size) (g : Fin 23 → Fin q.run'.2.size)
    (hf : Function.Surjective f)
    (h : ∀ i (x : X) (r : R), (built p).wire (some (.gate (f i))) x r =
      (built q).wire (some (.gate (g i))) x r)
    (ho : ∀ l j x r, (built p).wire ((built p).out l j) x r =
      (built q).wire ((built q).out l j) x r)
    (hs : IsSNI (built q) 1)
    (hc : Implements (built q) (addEncoding 2 B) (xorEncoding 2 4) fun s => s) :
    IsSNI (built p) 1 ∧ Implements (built p) (addEncoding 2 B) (xorEncoding 2 4) fun s => s :=
  transfer _ _ (wires p q f g hf h) ho hs hc

private theorem onto : Function.Surjective (id : Fin 23 → Fin 23) := Function.surjective_id

private theorem spec : IsSNI small 1 ∧
    Implements small (addEncoding 2 B) (xorEncoding 2 4) fun s => s := by
  -- Let the kernel reduce both program sizes when checking the application.
  run_tac
    let k := Lean.mkNatLit 4
    let atFour := fun name => Lean.mkApp (Lean.mkConst name) k
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkAppN (Lean.mkConst ``proved)
      #[Lean.mkConst ``twentyThreeBody, atFour ``goubinA2BOneRandBody,
        Lean.mkConst ``idx, Lean.mkConst ``idx', Lean.mkConst ``onto,
        Lean.mkConst ``gates, Lean.mkConst ``out, atFour ``goubinA2BOneRand_isSNI,
        atFour ``goubinA2BOneRand_implements])

end FirstCarry

open FirstCarry

/-- Every retained wire has the same function as in the one-word conversion. -/
theorem twentyThree_isSNI : IsSNI (twentyThree.toGadget (wordInterp 4)) 1 := spec.1

/-- The four-bit circuit implements A2B and satisfies 1-PINI. -/
theorem twentyThree_isPINIA2B : IsPINIA2B twentyThree :=
  ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 twentyThreeBody (by decide +kernel), spec.2,
    IsSNI.isPINI_each_order twentyThree_isSNI 1⟩

/-- The exact costs at width four. -/
theorem twentyThree_cost : twentyThree.size = 23 ∧ twentyThree.randCount = 1 := ⟨len,rfl⟩

/-- The two-share PINI minimum at width four is at most twenty-three. -/
theorem piniA2BGateComplexity_four_le : piniA2BGateComplexity 4 ≤ 23 := by
  have h := minCost_le (cost := fun c : A2BCircuit 4 => c.size) twentyThree_isPINIA2B
  rw [twentyThree_cost.1] at h
  exact h

end Masking.PINILimits
