/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Serial
public import Masking.Explore.A2BCostAlt.SerialBits
public import Masking.Explore.A2BCostAlt.Variants
public import Masking.Circuit.Execution
public import Masking.Complexity.LowerBound
import Mathlib.Tactic.FinCases

/-!
# Verification of the serial conversion and selection by word width

The invariant gives each register as a function of the secret and the second
share. Each step preserves single wire security for the entire program.
Forwarding handles widths zero and one for both carry circuits. The shift
lower bound and the cost of `fast` bound the minimum in the restricted basis.
-/

@[expose] public section

namespace Masking.A2BCostAlt.Serial

variable {k : ℕ}

private def vec (x r : BitVec k) : Fin 2 → BitVec k :=
  Word.inputs (fun _ : Fin 1 => ![x-r,r]) (fun _ : Fin 0 => 0)

private def val (s : Word.State k 2) (b : WireId) : Obs k :=
  fun x r => Word.valAt s (vec x r) b

private def Clean (s : Word.State k 2) : Prop :=
  ∀ b, b < 2 + s.size → Safe (val s b)

private structure Has (s : Word.State k 2) (b : WireId) (f : Obs k) : Prop where
  lt : b < 2 + s.size
  eq : ∀ x r, val s b x r = f x r

private structure More (s t : Word.State k 2) (g d : ℕ) : Prop where
  step : Word.Step s t g 0 d
  clean : Clean s → Clean t

variable {s t u : Word.State k 2} {a b : WireId} {f g : Obs k} {n l n' l' : ℕ}

private theorem More.trans (h : More s t n l) (h' : More t u n' l') :
    More s u (n+n') (l+l') := ⟨h.step.trans h'.step, h'.clean ∘ h.clean⟩

private theorem Has.keep (v : Has s b f) (h : More s t n l) : Has t b f :=
  ⟨h.step.valid v.lt, fun x r => (h.step.old _ _ v.lt).trans (v.eq x r)⟩

private theorem Has.as (h : Has s b f) (e : ∀ x r, f x r = g x r) : Has s b g :=
  ⟨h.lt, fun x r => (h.eq x r).trans (e x r)⟩

private theorem Has.safe (v : Has s b f) (hf : Safe f) : Safe (val s b) := by
  rw [show val s b = f from funext fun x => funext (v.eq x)]
  exact hf

private theorem inputA (s : Word.State k 2) : Has s 0 (fun x r => x-r) :=
  ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _),
    fun x r => Word.valAt_share s (fun _ : Fin 1 => ![x-r,r])
    (fun _ : Fin 0 => 0) 0 0⟩

private theorem inputR (s : Word.State k 2) : Has s 1 (fun _ r => r) :=
  ⟨Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right _ _),
    fun x r => Word.valAt_share s (fun _ : Fin 1 => ![x-r,r])
    (fun _ : Fin 0 => 0) 0 1⟩

private theorem gate (h : Word.Step s t 1 0 l) (hf : Safe f)
    (he : ∀ x r, val t (2+s.size) x r = f x r) :
    More s t 1 l ∧ Has t (2+s.size) f := by
  refine ⟨⟨h, ?_⟩, h.last, he⟩
  intro hs i hi
  by_cases he' : i < 2 + s.size
  · have eq : val t i = val s i := by funext x r; exact h.old _ _ he'
    rw [eq]
    exact hs _ he'
  · rw [h.size] at hi
    rw [show i = 2 + s.size by omega]
    exact Has.safe ⟨h.last, he⟩ hf

private def Run (s : Word.State k 2) (p : Builder k WireId) (n l : ℕ) (f : Obs k) : Prop :=
  ∃ b t, p s = (b,t) ∧ More s t n l ∧ Has t b f

private theorem runXor (ha : Has s a f) (hb : Has s b g)
    (hs : Safe (fun x r => f x r ^^^ g x r)) :
    Run s (Word.xor a b) 1 0 (fun x r => f x r ^^^ g x r) := by
  obtain ⟨t,e,h,v⟩ := Word.run_xor s ha.lt hb.lt
  exact ⟨_, t, e, gate h hs fun x r => (v _).trans (congrArg₂ (· ^^^ ·) (ha.eq x r) (hb.eq x r))⟩

private theorem runAnd (ha : Has s a f) (hb : Has s b g)
    (hs : Safe (fun x r => f x r &&& g x r)) :
    Run s (Word.and a b) 1 1 (fun x r => f x r &&& g x r) := by
  obtain ⟨t,e,h,v⟩ := Word.run_and s ha.lt hb.lt
  exact ⟨_, t, e, gate h hs fun x r => (v _).trans (congrArg₂ (· &&& ·) (ha.eq x r) (hb.eq x r))⟩

private theorem runOr (ha : Has s a f) (hb : Has s b g)
    (hs : Safe (fun x r => f x r ||| g x r)) :
    Run s (Word.or a b) 1 1 (fun x r => f x r ||| g x r) := by
  obtain ⟨t,e,h,v⟩ := Word.run_emitL s .or [a,b] rfl (by simp [Word.Valid, ha.lt, hb.lt])
  exact ⟨_, t, e, gate h hs fun x r => (v _).trans (congrArg₂ (· ||| ·) (ha.eq x r) (hb.eq x r))⟩

private theorem runShl (ha : Has s a f) (i : ℕ) (hf : Safe f) :
    Run s (Word.shl a i) 1 0 (fun x r => f x r <<< i) := by
  obtain ⟨t,e,h,v⟩ := Word.run_shl s ha.lt i
  exact ⟨_, t, e, gate h (hf.map (· <<< i)) fun x r =>
    (v _).trans (congrArg (fun w : BitVec k => w <<< i) (ha.eq x r))⟩

private theorem readBit (ha : Has s a f) (hb : Has s b (fun _ _ => 1)) (i : ℕ) (hf : Safe f) :
    Run s (extract a b i) 2 1 (fun x r => bit i (f x r)) := by
  obtain ⟨t,e,h,v⟩ := Word.run_emitL s (.shr i) [a] rfl (by simp [Word.Valid, ha.lt])
  change Word.shr a i s = _ at e
  obtain ⟨h₁,v₁⟩ := gate h (hf.map (· >>> i)) (fun x r =>
    (v _).trans (congrArg (fun w : BitVec k => w >>> i) (ha.eq x r)))
  obtain ⟨d,u,e₂,h₂,v₂⟩ := runAnd v₁ (hb.keep h₁) (hf.map (fun w => (w >>> i) &&& 1))
  exact ⟨d, u, by simp only [extract, BuildM.bind_apply, e, e₂], h₁.trans h₂,
    v₂.as (fun x r => extract_eq (f x r) i)⟩

private structure Ready (s : Word.State k 2) (p : Registers) (i : ℕ) : Prop where
  one : Has s p.one (fun _ _ => 1)
  r : Has s p.r (fun _ r => bit i r)
  u : Has s p.u (left i)
  v : Has s p.v (right i)
  acc : Has s p.acc (fun x r => part (i+1) (x ^^^ r))

private theorem safeA : Safe (fun x r : BitVec k => x-r) := safe_tri triangular_sub

private theorem safeR : Safe (fun _ r : BitVec k => r) := fun _ _ => SameDist.refl _

private theorem safePad (w : BitVec k → BitVec k) :
    Safe (fun x r => w x ^^^ r) := safe_tri (fun x => triangular_pad (w x))

private theorem initial (s : Word.State k 2) :
    ∃ p t, loop 0 s = (p,t) ∧ More s t 3 2 ∧ Ready t p 0 := by
  obtain ⟨t,e,h,v⟩ := Word.run_const s 1
  have hs : Safe (fun _ _ : BitVec k => (1 : BitVec k)) := fun _ _ => SameDist.refl _
  obtain ⟨h₁,v₁⟩ := gate h hs (fun x r => v (vec x r))
  obtain ⟨j,u,e₂,h₂,v₂⟩ := runAnd (inputR t) v₁ (safeR.map (· &&& 1))
  obtain ⟨l,z,e₃,h₃,v₃⟩ := runAnd (inputA u) (v₁.keep h₂) (safeA.map (· &&& 1))
  have vj : Has z j (fun _ r => bit 0 r) := (v₂.keep h₃).as
    (fun _ _ => BitVec.and_one_eq_setWidth_ofBool_getLsbD)
  have vl : Has z l (left 0) := v₃.as (fun x r =>
    BitVec.and_one_eq_setWidth_ofBool_getLsbD.trans (first_bits x r).1)
  refine ⟨⟨_,j,l,j,l⟩,z,?_,(h₁.trans h₂).trans h₃,
    ⟨v₁.keep (h₂.trans h₃), vj, vl, vj.as (fun x r => (first_bits x r).2),
      vl.as (fun x r => (part_one (x ^^^ r)).symm)⟩⟩
  simp only [loop, BuildM.bind_apply, e, e₂, e₃, BuildM.pure_apply]

private theorem advance {p : Registers} {i : ℕ} (v : Ready s p i) (hi : i+1 < k) :
    ∃ q u, next p (i+1) s = (q,u) ∧ More s u 14 5 ∧ Ready u q (i+1) := by
  obtain ⟨r',s₁,e₁,h₁,v₁⟩ := readBit (inputR s) v.one (i+1) safeR
  obtain ⟨_,_,e₂,h₂,v₂⟩ := readBit (inputA s₁) (v.one.keep h₁) (i+1) safeA
  have h₁₂ := h₁.trans h₂
  obtain ⟨_,_,e₃,h₃,v₃⟩ := runXor (v.r.keep h₁₂) (v₁.keep h₂) (safeR.map (delta i))
  have h₁₃ := h₁₂.trans h₃
  obtain ⟨_,_,e₄,h₄,v₄⟩ := runOr (v.v.keep h₁₃) v₃ (safe_or i hi)
  have ht : Safe (fun x r : BitVec k => left i x r ^^^ delta i r) := by
    simp only [pad_eq _ _ i hi]
    exact (safePad (· <<< 1)).map (bit (i+1))
  obtain ⟨_,_,e₅,h₅,v₅⟩ := runXor (v.u.keep (h₁₃.trans h₄)) (v₃.keep h₄) ht
  have h₁₅ := h₁₃.trans (h₄.trans h₅)
  have hc : Safe (fun x r : BitVec k => right i x r &&& (left i x r ^^^ delta i r)) := by
    simp only [pad_eq _ _ i hi]
    exact safe_and i hi
  obtain ⟨_,_,e₆,h₆,v₆⟩ := runAnd (v.v.keep h₁₅) v₅ hc
  have hv : Safe (fun x r : BitVec k => (right i x r ||| delta i r) ^^^
      (right i x r &&& (left i x r ^^^ delta i r))) := by
    simp only [right_step _ _ i hi]
    exact safe_right (i+1)
  obtain ⟨b,_,e₇,h₇,v₇⟩ := runXor (v₄.keep (h₅.trans h₆)) v₆ hv
  have vb : Has _ b (right (i+1)) := v₇.as fun x r => right_step x r i hi
  have h₃₇ := (((h₃.trans h₄).trans h₅).trans h₆).trans h₇
  have h₁₇ := h₁₂.trans h₃₇
  obtain ⟨_,_,e₈,h₈,v₈⟩ := runXor (v₂.keep h₃₇) (v.r.keep h₁₇) (safe_aligned i hi)
  have hw : Safe (fun x r : BitVec k =>
      bit (i+1) (x-r) ^^^ bit i r ^^^ right (i+1) x r) := by
    simp only [bridge]
    exact (safePad (· >>> 1)).map (bit i)
  obtain ⟨_,_,e₉,h₉,v₉⟩ := runXor v₈ (vb.keep h₈) hw
  have vw : Has _ _ (fun x r => bit i ((x >>> 1) ^^^ r)) := v₉.as fun x r => bridge x r i
  have hu : Safe (fun x r : BitVec k => bit i ((x >>> 1) ^^^ r) ^^^ delta i r) := by
    simp only [left_step]
    exact (safePad id).map (bit (i+1))
  have h₄₉ := (((h₄.trans h₅).trans h₆).trans h₇).trans (h₈.trans h₉)
  obtain ⟨a,_,e₁₀,h₁₀,v₁₀⟩ := runXor vw (v₃.keep h₄₉) hu
  have va : Has _ a (left (i+1)) := v₁₀.as fun x r => left_step x r i
  obtain ⟨_,_,e₁₁,h₁₁,v₁₁⟩ := runShl va (i+1) ((safePad id).map (bit (i+1)))
  have h₈₁₁ := (h₈.trans h₉).trans (h₁₀.trans h₁₁)
  have h₁₁₁ := h₁₇.trans h₈₁₁
  have ha : Safe (fun x r : BitVec k =>
      part (i+1) (x ^^^ r) ||| (left (i+1) x r <<< (i+1))) := by
    simp only [left, part_succ]
    exact (safePad id).map (part (i+1+1))
  obtain ⟨acc,u,e₁₂,h₁₂',v₁₂⟩ := runOr (v.acc.keep h₁₁₁) v₁₁ ha
  have h := h₁₁₁.trans h₁₂'
  refine ⟨⟨p.one,r',a,b,acc⟩, u, ?_, h, ⟨v.one.keep h,
    v₁.keep (((h₂.trans h₃₇).trans h₈₁₁).trans h₁₂'), va.keep (h₁₁.trans h₁₂'),
    vb.keep (h₈₁₁.trans h₁₂'), v₁₂.as (fun x r => part_succ (x ^^^ r) (i+1))⟩⟩
  simp only [next, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀,
    e₁₁, e₁₂, BuildM.pure_apply]

private theorem runLoop (s : Word.State k 2) (i : ℕ) (hi : i ≤ k-1) :
    ∃ p t, loop i s = (p,t) ∧ More s t (3 + 14*i) (2 + 5*i) ∧ Ready t p i := by
  induction i with
  | zero => exact initial s
  | succ i ih =>
    obtain ⟨_,_,e₀,h₀,v₀⟩ := ih (by omega)
    obtain ⟨p,t,e₁,h₁,v₁⟩ := advance v₀ (by omega)
    refine ⟨p,t,?_,?_,v₁⟩
    · simp only [loop, BuildM.bind_apply, e₀, e₁]
    · have h := h₀.trans h₁
      exact ⟨h.step.cast (by omega) rfl (by omega), h.clean⟩

private theorem cleanEmpty (k : ℕ) : Clean (BuildState.empty (wordSignature k) 2) := by
  intro i hi
  change i < 2 at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact (inputA _).safe safeA
  · exact (inputR _).safe safeR

private theorem runBody (k : ℕ) :
    ∃ i t, (body k).run' = ([[i,1]],t) ∧ t.ok = true ∧ t.nextRand = 0 ∧
      t.size = 3 + 14 * (k-1) ∧ Clean t ∧ Has t i (fun x r => x ^^^ r) := by
  let s := BuildState.empty (wordSignature k) (1*2+0)
  obtain ⟨p,t,e,h,v⟩ := runLoop s (k-1) le_rfl
  refine ⟨p.acc,t,?_,h.step.ok.trans rfl,h.step.rand.trans rfl,
    h.step.size.trans (Nat.zero_add _),h.clean (cleanEmpty k),v.acc.as ?_⟩
  · change body k s = _
    simp only [body, BuildM.bind_apply, e, BuildM.pure_apply]
  · intro x r
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [part, hj, show j < k-1+1 by omega]

/-- Every gate and output reference passes the builder check. -/
theorem buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 0 (body k) = true := by
  obtain ⟨i,t,e,h,r,_,_,v⟩ := runBody k
  refine Word.buildOk_single (m := 1) (n := 2) (o := 2) (r := 0) (body := body k)
    e h r ?_ rfl
  simp [Word.Valid, v.lt, (inputR t).lt]

/-- The initial three gates are followed by fourteen gates per additional bit. -/
theorem size (k : ℕ) : (circuit k).size = 3 + 14 * (k-1) := by
  obtain ⟨_,t,e,_,_,sz,_⟩ := runBody k
  change (body k).run'.2.size = _
  rw [e]
  exact sz

private theorem readOutputs (p : Builder k (List (List WireId))) (e : p.run' = ([[a,b]],t))
    (v : Has t a f) (w : Has t b g) (y : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    ((MaskedCircuit.build 1 2 2 1 0 p).toGadget (wordInterp k)).output y ρ 0 =
      ![f (y 0 0 + y 0 1) (y 0 1), g (y 0 0 + y 0 1) (y 0 1)] := by
  let x := y 0 0 + y 0 1
  let r := y 0 1
  have he : Word.inputs y ρ = vec x r := by
    have hy : y = fun _ => ![x-r,r] := by
      funext j l
      rw [Subsingleton.elim j 0]
      fin_cases l <;> simp [x,r]
    have hr : ρ = fun _ => 0 := funext fun j => Fin.elim0 j
    exact congrArg₂ Word.inputs hy hr
  apply List.ofFn_injective
  refine (Word.output_list (m := 1) (n := 2) (o := 2) (r := 0)
    (body := p) e rfl y ρ 0).trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, he]
  exact congrArg₂ List.cons (v.eq x r) (congrArg (fun a => [a]) (w.eq x r))

/-- The serial conversion retains the second share. -/
theorem output (k : ℕ) (y : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    ((circuit k).toGadget (wordInterp k)).output y ρ 0 =
      ![(y 0 0 + y 0 1) ^^^ y 0 1, y 0 1] := by
  obtain ⟨i,t,e,_,_,_,_,v⟩ := runBody k
  exact readOutputs (body k) e v (inputR t) y ρ

/-- Correctness for every width, including width zero. -/
theorem implements (k : ℕ) :
    Implements ((circuit k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro y ρ i
  change Fin 0 → BitVec k at ρ
  rw [Subsingleton.elim i 0, output k y ρ]
  simp [addEncoding, xorEncoding, Fin.sum_univ_two, xorSum_two, BitVec.xor_assoc]

private theorem secure_zero (b : Builder k (List (List WireId))) (hs : Clean b.run'.2) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 0 b).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  let e : BitVec k ≃ BitVec k × (Fin 0 → BitVec k) :=
    ⟨fun r => (r, fun _ => 0), Prod.fst, fun _ => rfl,
      fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  exact secure_of_clean e b hs

/-- The circuit is secure against one probe with no fresh random words. -/
theorem isProbingSecure (k : ℕ) :
    IsProbingSecure ((circuit k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply secure_zero (body k)
  obtain ⟨_,_,e,_,_,_,h,_⟩ := runBody k
  rw [e]
  exact h

/-- The serial circuit meets the implementation predicate of the complexity library. -/
theorem secure (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (circuit k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 0 _ (buildOk k), implements k, isProbingSecure k⟩

/-- The exact minimum number of fresh words for first order arithmetic to Boolean conversion. -/
theorem randomness_minimum (k : ℕ) :
    probingComplexity (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 MaskedCircuit.randCount = 0 := by
  refine le_antisymm ?_ zero_le
  exact minCost_le (cost := MaskedCircuit.randCount) (secure k)

private theorem runLow (k m : ℕ) (hm : m < k) :
    ∃ i j t, (lowBody k m).run' = ([[i,j]],t) ∧ t.ok = true ∧ t.nextRand = 0 ∧
      t.size = 5 + 14 * m ∧ Clean t ∧ Has t i (fun x r => part (m+1) (x ^^^ r)) ∧
      Has t j (fun _ r => part (m+1) r) := by
  let s := BuildState.empty (wordSignature k) (1*2+0)
  let mask := (BitVec.allOnes (m+1)).setWidth k
  obtain ⟨p,t,e,h,v⟩ := runLoop s m (by omega)
  obtain ⟨t₁,e₁,h₁,v₁⟩ := Word.run_const t mask
  have hs : Safe (fun _ _ : BitVec k => mask) := fun _ _ => SameDist.refl _
  obtain ⟨h₁',v₁'⟩ := gate h₁ hs (fun x r => v₁ (vec x r))
  obtain ⟨j,u,e₂,h₂,v₂⟩ := runAnd (inputR t₁) v₁' (safeR.map (· &&& mask))
  have he := h₁'.trans h₂
  have hu := h.trans he
  refine ⟨p.acc,j,u,?_,hu.step.ok.trans rfl,hu.step.rand.trans rfl,?_,
    hu.clean (cleanEmpty k),v.acc.keep he,v₂.as ?_⟩
  · change lowBody k m s = _
    simp only [lowBody, BuildM.bind_apply, e, e₁, e₂, BuildM.pure_apply, mask]
  · rw [hu.step.size]
    change 0 + (3 + 14 * m + (1+1)) = _
    omega
  · intro x r
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [mask, part, hi, Bool.and_comm]

/-- The builder check for the low bits circuit. -/
theorem low_buildOk (k m : ℕ) (hm : m < k) :
    MaskedCircuit.buildOk 1 2 2 1 0 (lowBody k m) = true := by
  obtain ⟨_,_,_,e,h,r,_,_,v,w⟩ := runLow k m hm
  refine Word.buildOk_single (m := 1) (n := 2) (o := 2) (r := 0) (body := lowBody k m)
    e h r ?_ rfl
  simp [Word.Valid, v.lt, w.lt]

/-- For fixed `m`, computing `m+1` bits costs `5 + 14*m` gates and no fresh words. -/
theorem low_cost (k m : ℕ) (hm : m < k) :
    (low k m).size = 5 + 14*m ∧ (low k m).randCount = 0 := by
  obtain ⟨_,_,_,e,_,_,sz,_⟩ := runLow k m hm
  refine ⟨?_,rfl⟩
  change (lowBody k m).run'.2.size = _
  rw [e]
  exact sz

/-- Both output shares have zeros outside the requested positions. -/
theorem low_output (k m : ℕ) (hm : m < k) (y : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    ((low k m).toGadget (wordInterp k)).output y ρ 0 =
      ![part (m+1) ((y 0 0 + y 0 1) ^^^ y 0 1), part (m+1) (y 0 1)] := by
  obtain ⟨_,_,_,e,_,_,_,_,v,w⟩ := runLow k m hm
  exact readOutputs (lowBody k m) e v w y ρ

/-- The decoded result is the low part of the secret, zero extended to the word width. -/
theorem low_secure (k m : ℕ) (hm : m < k) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => fun i => part (m+1) (s i)) 1 (low k m) := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 0 _ (low_buildOk k m hm), ?_, ?_⟩
  · intro y ρ i
    change Fin 0 → BitVec k at ρ
    rw [Subsingleton.elim i 0, low_output k m hm y ρ]
    simp [part, addEncoding, xorEncoding, Fin.sum_univ_two, xorSum_two, BitVec.xor_assoc]
  · apply secure_zero (lowBody k m)
    obtain ⟨_,_,_,e,_,_,_,h,_⟩ := runLow k m hm
    rw [e]
    exact h

/-- Forwarding the inputs costs no gates and reveals only the original shares. -/
theorem forward_spec (k : ℕ) :
    (forward k).size = 0 ∧ (forward k).randCount = 0 ∧ (forward k).WellFormed ∧
    IsProbingSecure ((forward k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  let p : Builder k (List (List WireId)) := pure [[0,1]]
  exact ⟨rfl, rfl, MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 0 p rfl,
    secure_zero p (cleanEmpty k)⟩

/-- Forwarding also converts all secrets of widths zero and one. -/
theorem forward_secure (k : ℕ) (hk : k ≤ 1) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (forward k) := by
  obtain ⟨_,_,hw,hs⟩ := forward_spec k
  refine ⟨hw,?_,hs⟩
  intro y ρ i
  rw [Subsingleton.elim i 0]
  let p : Builder k (List (List WireId)) := pure [[0,1]]
  let s := BuildState.empty (wordSignature k) (1*2+0)
  have ho : ((forward k).toGadget (wordInterp k)).output y ρ 0 =
      ![(y 0 0 + y 0 1) - y 0 1, y 0 1] :=
    readOutputs p rfl (inputA s) (inputR s) y ρ
  rw [ho]
  simp only [addEncoding, xorEncoding, Fin.sum_univ_two, xorSum_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right]
  simpa [goubinU] using (add_eq_xor_goubinU (y 0 0) (y 0 1) 0 hk).symm

end Masking.A2BCostAlt.Serial

namespace Masking.A2BCostAlt

/-- Use zero gates below width two and the selected carry parameters otherwise. -/
def fast (k : ℕ) := if k ≤ 1 then Serial.forward k else conversion k

/-- At every width this circuit uses at most one fresh word.
At positive widths it strictly improves the library gate count. -/
theorem fast_spec (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (fast k) ∧
    (fast k).randCount ≤ 1 ∧ (fast k).size = (if k ≤ 1 then 0 else gates k) ∧
    (1 ≤ k → (fast k).size < (goubinA2B k).size) ∧
    (fast k).size ≤ 18 + 16 * Nat.clog 2 (k - 2) := by
  unfold fast
  split
  next hk =>
    obtain ⟨hs,hr,_⟩ := Serial.forward_spec k
    refine ⟨Serial.forward_secure k hk, hr.le.trans (by decide), hs, ?_, hs.le.trans (Nat.zero_le _)⟩
    intro hpos
    rw [hs, goubinA2B_size k hpos]
    omega
  next hk =>
    refine ⟨conversion_secure k, le_of_eq (randCount k (exponent k) (rounds k (exponent k))),
      conversion_size k, fun _ => smaller k (by omega), ?_⟩
    rw [conversion_size]
    exact logarithmic k

/-- Forwarding and the selected carry circuit both use only bitwise gates and shifts. -/
theorem fast_no_arithmetic (k : ℕ) : (fast k).countOps arithmetic = 0 := by
  unfold fast
  split
  · rfl
  · exact no_arithmetic k (exponent k) (rounds k (exponent k))

/-- Minimum gate count for secure conversion without negation, addition or subtraction. -/
noncomputable def restrictedCost (k : ℕ) : ℕ∞ :=
  minCost (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 =>
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s) 1 c ∧ c.countOps arithmetic = 0) MaskedCircuit.size

/-- The shift bound and the cost of `fast` bound the minimum at every width. -/
theorem restrictedCost_bounds (k : ℕ) :
    ↑(Nat.clog 2 k) ≤ restrictedCost k ∧
      restrictedCost k ≤ ↑(18 + 16 * Nat.clog 2 (k - 2) : ℕ) := by
  constructor
  · apply le_minCost_iff.mpr
    rintro c ⟨hc, ha⟩
    have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (size_lower_bound c ha hc.2.1)
    exact_mod_cast h
  · obtain ⟨h, _, _, _, hs⟩ := fast_spec k
    exact le_trans (b := ↑(fast k).size)
      (minCost_le (a := fast k) ⟨h, fast_no_arithmetic k⟩) (by exact_mod_cast hs)

/-- Forward widths zero and one. Use the selected circuit with shared products otherwise. -/
def reuse (k : ℕ) := if k ≤ 1 then Serial.forward k else Reuse.conversion k

/-- The circuit with shared products is correct and secure at every width.
Its exact counts use the selected parameters and it costs at most as much as `fast`. -/
theorem reuse_spec (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (reuse k) ∧
    (reuse k).randCount = (if k ≤ 1 then 0 else 1) ∧
    (reuse k).size = (if k ≤ 1 then 0 else Reuse.gates k) ∧
    (reuse k).countOps arithmetic = 0 ∧ (reuse k).size ≤ (fast k).size := by
  unfold reuse fast
  split
  next hk => exact ⟨Serial.forward_secure k hk, rfl, rfl, rfl, le_rfl⟩
  next =>
    refine ⟨Reuse.conversion_secure k, rfl, Reuse.conversion_size k,
      Reuse.no_arithmetic _ _ _, ?_⟩
    rw [Reuse.conversion_size, conversion_size]
    exact Reuse.gates_le_original k

/-- At width two the masked generate word already contains the only visible carry. -/
theorem reuse_two : (reuse 2).size = 9 := by
  rw [(reuse_spec 2).2.2.1]
  decide

/-- At width 32 three squares and four updates give 78 gates. -/
theorem reuse_32 :
    Reuse.exponent 32 = 3 ∧ rounds 32 (Reuse.exponent 32) = 4 ∧ (reuse 32).size = 78 := by
  rw [(reuse_spec 32).2.2.1]
  decide

end Masking.A2BCostAlt
