/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.LogA2B
public import Masking.Explore.PINIConv.TwoShare
public import Masking.Security.MixedPINI.OneRand
public import Masking.Explore.A2BCostAlt.Wire
meta import Lean.Elab.Tactic

/-!
# A shifted initial carry for two-share A2B

Start the carry update with the shifted correction word. Its low two
bits already agree with the final carry. Each update supplies one bit.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv

/-- The one-word circuit with the shifted correction as its first carry. -/
def seedPrefix (k : ℕ) : BuildM (wordSignature k) 3 (WireId × WireId × WireId × WireId) := do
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
  let s ← Word.shl ω 1
  pure (g,x,ω,s)

/-- Update the shifted seed and return two shares masked by the random word. -/
def shiftSeedBody (k : ℕ) : BuildM (wordSignature k) 3 (List (List WireId)) := do
  let (g,x,ω,s) ← seedPrefix k
  let c ← goubinA2BLoopM 0 1 ω (k-2) s
  let out ← Word.xor g c
  pure [[out,x]]

/-- A two-share A2B with one random word and k minus two carry updates. -/
def shiftSeed (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (shiftSeedBody k)

namespace ShiftSeed

open A2BCostAlt
open Word (valAt)

variable {k : ℕ}

/-- The unshifted carry after n updates, starting with the masked correction. -/
def seed (a b r : BitVec k) : ℕ → BitVec k
  | 0 => bias a b r 0
  | n+1 => act 1 (a ^^^ b) (bias a b r 0) (seed a b r n)

/-- Each update preserves triangularity in the random word. -/
theorem tri (a b : BitVec k) (n : ℕ) : Triangular fun r => seed a b r n := by
  induction n with
  | zero => exact triangular_bias a b 0
  | succ n ih => exact triangular_act (triangular_bias a b 0) ih _ (by decide : 0 < 1)

/-- Each update extends agreement with the masked carry by one bit. -/
theorem seed_low (a b r : BitVec k) (n : ℕ) :
    Low (n+1) (seed a b r n) (carryOut a b r n) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [seed,bias,act,carryOut,goubinU]
  | succ n ih =>
    rw [seed,← act_one]
    intro i hi
    cases i with
    | zero => simp [act]
    | succ i => simp [act,ih i (by omega)]

/-- The shifted result supplies the complete masked carry. -/
theorem done (a b r : BitVec k) :
    seed a b r (k-2) <<< 1 = carryOut a b r (k-2) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ i => simp [seed_low a b r (k-2) i (by omega)]

private def g (a _ r : BitVec k) := r ^^^ ((r <<< 1) ^^^ a)
private def q (a b r : BitVec k) := (r &&& (r ^^^ b)) ^^^ (g a b r &&& b)
private def corr (a b r : BitVec k) := q a b r ^^^ ((r <<< 1) &&& a)

private theorem corr_eq (a b r : BitVec k) : corr a b r = bias a b r 0 := by
  simp only [corr,q,g,bias,act]
  generalize r <<< 1 = t
  ext i hi
  simp only [BitVec.getElem_and,BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases r[i] <;> cases t[i] <;> rfl

private theorem tri_g (a b : BitVec k) : Triangular (g a b) := by
  intro i hi u v h
  have e : (u <<< 1).getLsbD i = (v <<< 1).getLsbD i := by
    cases i with
    | zero => simp
    | succ i => simp [h i (by omega)]
  simp only [g,BitVec.getLsbD_xor,e]
  rw [Bool.xor_right_comm, Bool.xor_right_comm (v.getLsbD i)]
  simp

private theorem tri_q (a b : BitVec k) : Triangular (q a b) := by
  have e : q a b = fun r => bias a b r 0 ^^^ (a &&& (r <<< 1)) := by
    funext r
    rw [← corr_eq,corr,BitVec.and_comm a,BitVec.xor_assoc]
    simp
  rw [e]
  exact (triangular_bias a b 0).xor (triangular_id.shift_and a (by decide))

private abbrev Local (f : Ternary k) := ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f
private def left {f : Ternary k} (h : Loc {0} f) : {f : Ternary k // Local f} :=
  ⟨f,{0},by simp,h⟩
private def right {f : Ternary k} (h : Loc {1} f) : {f : Ternary k // Local f} :=
  ⟨f,{1},by simp,h⟩
private def free {f : Ternary k} (h : Loc ∅ f) : {f : Ternary k // Local f} :=
  ⟨f,∅,by simp,h⟩

private theorem perm (a b : BitVec k) : Function.Bijective (corr a b) := by
  rw [show corr a b = fun r => bias a b r 0 from funext (corr_eq a b)]
  exact (triangular_bias a b 0).bijective

private def wires (k : ℕ) : List {f : Ternary k // Local f} :=
  [left (loc_fst (fun a _ => a)), right (loc_snd (fun b _ => b)),
   left (loc_fst (fun _ r => r)), left (loc_fst (fun _ r => r <<< 1)),
   right (loc_snd (fun b r => r ^^^ b)), right (loc_snd (fun b r => r &&& (r ^^^ b))),
   left (loc_fst (fun a r => (r <<< 1) ^^^ a)), left (loc_fst (fun a r => r ^^^ ((r <<< 1) ^^^ a))),
   right (loc_second (fun b z => z &&& b) g (fun a b => (tri_g a b).bijective)),
   free (loc_none id q (fun a b => (tri_q a b).bijective)),
   left (loc_fst (fun a r => (r <<< 1) &&& a)),
   free (loc_none id corr perm), free (loc_none (· <<< 1) corr perm)]

private abbrev start (k : ℕ) := (seedPrefix k).run'.2
private def wire (k i : ℕ) : Ternary k := fun a b r => valAt (start k) (triple a b r) i

private theorem table (k : ℕ) :
    List.ofFn (fun i : Fin 13 => wire k i) = (wires k).map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem start_loc (k : ℕ) : WireLoc (start k) := by
  intro i hi
  change i < 13 at hi
  have h : wire k i ∈ (wires k).map Subtype.val := by
    rw [← table,List.mem_ofFn]
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨f,_,hf⟩ := List.mem_map.mp h
  exact (show Local (wire k i) from hf ▸ f.property)

private theorem keep {s t : Word.State k 3} {d : ℕ} (hs : WireLoc s)
    (h : Word.Step s t 1 0 d) (hz : {f : Ternary k // Local f})
    (he : ∀ a b r, valAt t (triple a b r) (3+s.size) = hz.val a b r) :
    WireLoc t := by
  intro i hi
  rw [h.size] at hi
  by_cases ht : i < 3+s.size
  · simp only [h.old _ _ ht]
    exact hs i ht
  rw [show i = 3+s.size by omega]
  simp only [he]
  exact hz.property

private def half (n : ℕ) (a b r : BitVec k) :=
  ((seed a b r n <<< 1) &&& b) ^^^ bias a b r 0

private theorem tri_half (a b : BitVec k) (n : ℕ) : Triangular (half n a b) := by
  change Triangular fun r => half n a b r
  simp only [half,BitVec.and_comm _ b,BitVec.xor_comm _ (bias _ _ _ _)]
  exact (triangular_bias a b 0).xor ((tri a b n).shift_and b (by decide))

private theorem update (n : ℕ) (a b r : BitVec k) :
    half n a b r ^^^ ((seed a b r n <<< 1) &&& a) = seed a b r (n+1) := by
  rw [seed,act,half]
  generalize seed a b r n <<< 1 = t
  generalize bias a b r 0 = w
  ext i hi
  simp only [BitVec.getElem_and,BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases w[i] <;> cases t[i] <;> rfl

private theorem loop (m n : ℕ) (s : Word.State k 3) (t : WireId)
    (hs : WireLoc s) (ht : t < 3+s.size) (hw : 11 < 3+s.size)
    (vt : ∀ a b r, valAt s (triple a b r) t = seed a b r n <<< 1)
    (vw : ∀ a b r, valAt s (triple a b r) 11 = bias a b r 0) :
    ∃ z u, goubinA2BLoopM 0 1 11 m t s = (z,u) ∧ Word.Step s u (5*m) 0 (2*m) ∧
      z < 3+u.size ∧ WireLoc u ∧ ∀ a b r, valAt u (triple a b r) z = seed a b r (n+m) <<< 1 := by
  induction m generalizing s t n with
  | zero => exact ⟨t,s,rfl,Word.Step.refl _,ht,hs,vt⟩
  | succ m ih =>
    let f := fun a b r : BitVec k => seed a b r n
    have perm (a b) : Function.Bijective (f a b) := (tri a b n).bijective
    obtain ⟨s₁,e₁,h₁,v₁⟩ := Word.run_and s ht (by omega : 1 < 3+s.size)
    have u (a b r : BitVec k) :
        valAt s₁ (triple a b r) (3+s.size) = (seed a b r n <<< 1) &&& b := by
      rw [v₁,vt]
      exact congrArg ((seed a b r n <<< 1) &&& ·)
        (Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => r) 0 1)
    have l₁ := keep hs h₁ (right (loc_second (fun b z => (z <<< 1) &&& b) f perm)) u
    obtain ⟨s₂,e₂,h₂,v₂⟩ := Word.run_xor s₁ h₁.last (h₁.valid hw)
    have j (a b r : BitVec k) : valAt s₂ (triple a b r) (3+s₁.size) = half n a b r := by
      rw [v₂,u,h₁.old _ _ hw,vw,half]
    have l₂ := keep l₁ h₂ (free (loc_none id (half n)
      (fun a b => (tri_half a b n).bijective))) j
    have h₁₂ := h₁.trans h₂
    obtain ⟨s₃,e₃,h₃,v₃⟩ := Word.run_and s₂ (h₁₂.valid ht) (by omega : 0 < 3+s₂.size)
    have v (a b r : BitVec k) :
        valAt s₃ (triple a b r) (3+s₂.size) = (seed a b r n <<< 1) &&& a := by
      rw [v₃,h₁₂.old _ _ ht,vt]
      exact congrArg ((seed a b r n <<< 1) &&& ·)
        (Word.valAt_share s₂ (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => r) 0 0)
    have l₃ := keep l₂ h₃ (left (loc_first (fun a z => (z <<< 1) &&& a) f perm)) v
    obtain ⟨s₄,e₄,h₄,v₄⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have w (a b r : BitVec k) : valAt s₄ (triple a b r) (3+s₃.size) = seed a b r (n+1) := by
      rw [v₄,h₃.old _ _ h₂.last,j,v,update]
    let y := fun a b r : BitVec k => seed a b r (n+1)
    have py (a b) : Function.Bijective (y a b) := (tri a b (n+1)).bijective
    have l₄ := keep l₃ h₄ (free (loc_none id y py)) w
    obtain ⟨s₅,e₅,h₅,v₅⟩ := Word.run_shl s₄ h₄.last 1
    have x (a b r : BitVec k) :
        valAt s₅ (triple a b r) (3+s₄.size) = seed a b r (n+1) <<< 1 := by rw [v₅,w]
    have l₅ := keep l₄ h₅ (free (loc_none (· <<< 1) y py)) x
    have h := ((h₁₂.trans h₃).trans h₄).trans h₅
    obtain ⟨z,t',ez,hz,ht',l',v'⟩ := ih (n+1) s₅ _ l₅ h₅.last (h.valid hw) x
      (fun a b r => (h.old _ _ hw).trans (vw a b r))
    refine ⟨z,t',?_,(h.trans hz).cast (by omega) rfl (by omega),ht',l',?_⟩
    · simp only [goubinA2BLoopM,BuildM.bind_apply,e₁,e₂,e₃,e₄,e₅,ez]
    · rw [show n+(m+1) = n+1+m by omega]
      exact v'

private theorem finish (a b r : BitVec k) :
    g a b r ^^^ (seed a b r (k-2) <<< 1) = r ^^^ ((a+b) ^^^ b) := by
  rw [done,g,BitVec.xor_assoc,BitVec.xor_comm (r <<< 1),unmask,
    add_eq_xor_goubinU a b (k-2+1) (by omega)]
  congr 1
  generalize goubinU a b (k-2+1) = c
  rw [show a ^^^ b ^^^ c ^^^ b = a ^^^ c ^^^ (b ^^^ b) by ac_rfl]
  simp

private theorem initial (k : ℕ) :
    seedPrefix k (BuildState.empty (wordSignature k) 3) = ((7,4,11,12),start k) := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem run (k : ℕ) :
    ∃ z u, (shiftSeedBody k).run' = ([[z,4]],u) ∧
      u.size = 11+5*(k-2) ∧ u.ok = true ∧ u.nextRand = 1 ∧ z < 3+u.size ∧ WireLoc u ∧
      (∀ a b r, valAt u (triple a b r) z = r ^^^ ((a+b) ^^^ b)) ∧
      ∀ a b r, valAt u (triple a b r) 4 = r ^^^ b := by
  have h₄ : wire k 4 = fun _ b r => r ^^^ b :=
    Option.some.inj (congrArg (fun xs => xs[4]?) (table k))
  have h₇ : wire k 7 = g := Option.some.inj (congrArg (fun xs => xs[7]?) (table k))
  have h₁₁ : wire k 11 = corr := Option.some.inj (congrArg (fun xs => xs[11]?) (table k))
  have h₁₂ : wire k 12 = fun a b r => corr a b r <<< 1 :=
    Option.some.inj (congrArg (fun xs => xs[12]?) (table k))
  have sz : (start k).size = 10 := rfl
  obtain ⟨t,u,eu,hu,ht,hs,vu⟩ := loop (k-2) 0 (start k) 12 (start_loc k)
    (by rw [sz]; decide) (by rw [sz]; decide) (by
      intro a b r
      change wire k 12 a b r = _
      simp only [h₁₂,corr_eq,seed]) (by
      intro a b r
      change wire k 11 a b r = _
      rw [h₁₁,corr_eq])
  have hy : 7 < 3+(start k).size := by omega
  have hr : 4 < 3+(start k).size := by omega
  obtain ⟨v,ev,hv,vv⟩ := Word.run_xor u (hu.valid hy) ht
  have vz (a b r : BitVec k) :
      valAt v (triple a b r) (3+u.size) = r ^^^ ((a+b) ^^^ b) := by
    rw [vv,hu.old _ _ hy,vu,zero_add]
    change wire k 7 a b r ^^^ _ = _
    rw [h₇,finish]
  have last : Loc ∅ (fun a b r : BitVec k => r ^^^ ((a+b) ^^^ b)) :=
    loc_none id _ fun a b => xor_right_bijective _
  refine ⟨_,v,?_,?_,?_,?_,hv.last,keep hs hv (free last) vz,vz,?_⟩
  · simp only [shiftSeedBody,BuildM.run',BuildM.bind_apply,initial,eu,ev,BuildM.pure_apply]
  · rw [hv.size,hu.size,sz]
    omega
  · rw [hv.ok,hu.ok]
    rfl
  · rw [hv.rand,hu.rand]
    rfl
  · intro a b r
    rw [hv.old _ _ (hu.valid hr),hu.old _ _ hr]
    change wire k 4 a b r = _
    rw [h₄]

end ShiftSeed

open ShiftSeed

/-- The builder accepts the shifted seed at every width. -/
theorem shiftSeed_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (shiftSeedBody k) = true := by
  obtain ⟨z,u,e,sz,ok,rand,hz,_⟩ := ShiftSeed.run k
  refine Word.buildOk_single (m := 1) (n := 2) (r := 1) (o := 2) e ok rand ?_ rfl
  intro i hi
  rcases show i = z ∨ i = 4 by simpa using hi with rfl | rfl
  · exact hz
  · change 4 < 3+u.size
    omega

/-- Exact gate and random word counts, including widths zero and one. -/
theorem shiftSeed_cost (k : ℕ) :
    (shiftSeed k).size = 11+5*(k-2) ∧ (shiftSeed k).randCount = 1 := by
  obtain ⟨z,u,e,sz,_⟩ := ShiftSeed.run k
  refine ⟨?_,rfl⟩
  change (shiftSeedBody k).run'.2.size = _
  rw [e]
  exact sz

/-- The shifted seed implements the identity from additive to Boolean shares. -/
theorem shiftSeed_implements (k : ℕ) :
    Implements ((shiftSeed k).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s := by
  obtain ⟨z,u,e,_,_,_,_,_,vz,vr⟩ := ShiftSeed.run k
  intro x r i
  change Fin 1 → BitVec k at r
  rw [Subsingleton.elim i 0]
  refine (congrArg xorSum (output_eq_valAt (shiftSeedBody k) e x r)).trans ?_
  change xorSum _ = ∑ j, x 0 j
  rw [xorSum_two,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,vz,vr]
  rw [BitVec.xor_assoc, xor_left_comm _ (r 0),xor_cancel_left]
  simp [BitVec.xor_assoc]

/-- Each wire has a one-share simulator and each output has a zero-share simulator. -/
theorem shiftSeed_isSNI (k : ℕ) : IsSNI ((shiftSeed k).toGadget (wordInterp k)) 1 := by
  obtain ⟨z,u,e,_,_,_,_,hs,vz,vr⟩ := ShiftSeed.run k
  have hh : WireLoc (shiftSeedBody k).run'.2 := by rw [e]; exact hs
  apply isSNI_one_of_wire
  · intro w
    obtain ⟨S,hS,h⟩ := wires_simulatable (shiftSeedBody k) hh w
    exact ⟨fun _ => S,fun _ => hS,h⟩
  · intro l j
    rw [Subsingleton.elim l 0]
    have hi : Loc ∅ fun a b r => Word.valAt u (triple a b r) z := by
      simp only [vz]
      exact loc_none id _ fun a b => xor_right_bijective _
    have hj : Loc ∅ fun a b r => Word.valAt u (triple a b r) 4 := by
      simp only [vr]
      exact loc_none id _ fun a b => xor_right_bijective _
    have ho := out_simulatable (shiftSeedBody k) e hi hj j
    simp only [ite_self] at ho
    exact ho

/-- The two-share shifted seed satisfies PINI at each order. -/
theorem shiftSeed_isPINI (k t : ℕ) : IsPINI ((shiftSeed k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (shiftSeed_isSNI k) t

/-- The shifted seed meets the two-share gate complexity contract. -/
theorem shiftSeed_isPINIA2B (k : ℕ) : IsPINIA2B (shiftSeed k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (shiftSeed_buildOk k),
    shiftSeed_implements k,shiftSeed_isPINI k 1⟩

/-- The PINI upper bound at width four with one random word. -/
theorem piniA2BGateComplexity_four_le_twentyOne : piniA2BGateComplexity 4 ≤ 21 := by
  have h := minCost_le (cost := fun c : A2BCircuit 4 => c.size) (shiftSeed_isPINIA2B 4)
  rw [(shiftSeed_cost 4).1] at h
  exact h

end Masking.PINILimits
