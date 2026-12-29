/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.EvenMask
public import Masking.Explore.PINIJoined.Costs
public import Masking.Explore.PINIConv.EvenA2B
public import Masking.Explore.A2BCostAlt.Wire

/-!
# The even-mask A2B circuit at arbitrary width

After `i` iterations the live word is the XOR of the shifted tape and
`goubinU a b i`. The proof tracks the law of each intermediate wire.
The same induction tracks dependence on the tape through its shift.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits Cslib.Circuits A2BCostAlt
open Word (valAt)

variable {k : ℕ}

namespace Carry

private def initial (k : ℕ) : Word.State k 3 :=
  let s := (freshRand 2 (BuildState.empty (wordSignature k) 3)).2
  let s := (Word.shl 2 1 s).2
  let s := (Word.xor 1 3 s).2
  let s := (Word.shl 0 1 s).2
  let s := (Word.shl 1 1 s).2
  let s := (Word.shl 3 1 s).2
  let s := (Word.xor 6 3 s).2
  let s := (Word.and 5 8 s).2
  let s := (Word.xor 3 7 s).2
  let s := (Word.and 5 10 s).2
  let s := (Word.xor 11 3 s).2
  let s := (Word.xor 9 12 s).2
  let s := (Word.and 7 6 s).2
  (Word.xor 13 14 s).2

private def partialBias (a b r : BitVec k) := act 1 a (r ^^^ (a &&& b)) r

private def fixed (a b r : BitVec k) := bias a b r 0 <<< 1

private theorem partial_eq (a b r : BitVec k) :
    partialBias a b r <<< 1 =
      (a <<< 1 &&& (b <<< 1 ^^^ r <<< 1)) ^^^
        ((a <<< 1 &&& (r <<< 1 ^^^ (r <<< 1) <<< 1)) ^^^ r <<< 1) := by
  simp only [partialBias, act, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_and_distrib]
  generalize a <<< 1 = x
  generalize b <<< 1 = y
  generalize r <<< 1 = z
  generalize z <<< 1 = t
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> cases t[i] <;> rfl

private theorem fixed_eq (a b r : BitVec k) :
    fixed a b r = partialBias a b r <<< 1 ^^^ ((r <<< 1) <<< 1 &&& b <<< 1) := by
  simp only [fixed, partialBias, bias, act, BitVec.shiftLeft_xor_distrib,
    BitVec.shiftLeft_and_distrib]
  generalize a <<< 1 = x
  generalize b <<< 1 = y
  generalize r <<< 1 = z
  generalize z <<< 1 = t
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> cases t[i] <;> rfl

private def front (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ r => r, fun _ _ r => r <<< 1,
   fun _ b r => b ^^^ r <<< 1, fun a _ _ => a <<< 1, fun _ b _ => b <<< 1,
   fun _ _ r => (r <<< 1) <<< 1, fun _ b r => b <<< 1 ^^^ r <<< 1,
   fun a b r => a <<< 1 &&& (b <<< 1 ^^^ r <<< 1), fun _ _ r => r <<< 1 ^^^ (r <<< 1) <<< 1,
   fun a _ r => a <<< 1 &&& (r <<< 1 ^^^ (r <<< 1) <<< 1),
   fun a _ r => (a <<< 1 &&& (r <<< 1 ^^^ (r <<< 1) <<< 1)) ^^^ r <<< 1,
   fun a b r => partialBias a b r <<< 1, fun _ b r => (r <<< 1) <<< 1 &&& b <<< 1, fixed]

private theorem values (a b r : BitVec k) :
    Values (initial k) (triple a b r) ((front k).map fun f => f a b r) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b r
  have h := h.gate (.shl 1) [2] rfl (by simp)
  have h := h.gate .xor [1,3] rfl (by simp)
  have h := h.gate (.shl 1) [0] rfl (by simp)
  have h := h.gate (.shl 1) [1] rfl (by simp)
  have h := h.gate (.shl 1) [3] rfl (by simp)
  have h := h.gate .xor [6,3] rfl (by simp)
  have h := h.gate .and [5,8] rfl (by simp)
  have h := h.gate .xor [3,7] rfl (by simp)
  have h := h.gate .and [5,10] rfl (by simp)
  have h := h.gate .xor [11,3] rfl (by simp)
  have h := h.gate .xor [9,12] rfl (by simp)
  have h := h.gate .and [7,6] rfl (by simp)
  have h := h.gate .xor [13,14] rfl (by simp)
  simp only [front, List.map_cons, List.map_nil, fixed_eq, partial_eq]
  exact h

private structure Safe (s : Word.State k 3) : Prop where
  loc : WireLoc s
  shift : ShiftInvariant s

private theorem initial_safe (k : ℕ) : Safe (initial k) := by
  constructor
  · refine wireLoc_of_list (front k) values fun f hf => ?_
    simp only [front, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0}, by simp, loc_fst fun a _ => a⟩
    · exact ⟨{1}, by simp, loc_snd fun b _ => b⟩
    · exact ⟨{0}, by simp, loc_fst fun _ r => r⟩
    · exact ⟨{0}, by simp, loc_fst fun _ r => r <<< 1⟩
    · exact ⟨{1}, by simp, loc_snd fun b r => b ^^^ r <<< 1⟩
    · exact ⟨{0}, by simp, loc_fst fun a _ => a <<< 1⟩
    · exact ⟨{1}, by simp, loc_snd fun b _ => b <<< 1⟩
    · exact ⟨{0}, by simp, loc_fst fun _ r => (r <<< 1) <<< 1⟩
    · exact ⟨{1}, by simp, loc_snd fun b r => b <<< 1 ^^^ r <<< 1⟩
    · refine ⟨{0}, by simp, (loc_first (fun a u => a <<< 1 &&& u <<< 1)
        (fun _ b r => b ^^^ r) (fun _ b => xor_left_bijective b)).of_eq ?_⟩
      intro a b r
      rw [BitVec.shiftLeft_xor_distrib]
    · exact ⟨{0}, by simp, loc_fst fun _ r => r <<< 1 ^^^ (r <<< 1) <<< 1⟩
    · exact ⟨{0}, by simp, loc_fst fun a r => a <<< 1 &&& (r <<< 1 ^^^ (r <<< 1) <<< 1)⟩
    · exact ⟨{0}, by simp,
        loc_fst fun a r => (a <<< 1 &&& (r <<< 1 ^^^ (r <<< 1) <<< 1)) ^^^ r <<< 1⟩
    · exact ⟨∅, by simp, loc_none (· <<< 1) partialBias fun a b =>
        (triangular_act (triangular_pad_right (a &&& b)) triangular_id a
          (by decide : 0 < 1)).bijective⟩
    · exact ⟨{1}, by simp, loc_snd fun b r => (r <<< 1) <<< 1 &&& b <<< 1⟩
    · exact ⟨∅, by simp, loc_none (· <<< 1) (fun a b r => bias a b r 0)
        fun a b => (triangular_bias a b 0).bijective⟩
  · refine shiftInvariant_of_values (fun a b r => (front k).map fun f => f a b r) values ?_
    intro a b r r' h
    simp only [front, List.map_cons, List.map_nil, List.set, fixed_eq, partial_eq, h]

private theorem split_body (k : ℕ) :
    (evenA2BBody k).run' = ((do
      let d ← evenA2BLoopM 0 1 15 (k - 1) 3
      let x ← Word.xor 0 d
      pure [[x,4]]) : Body k) (initial k) := by
  let s₀ : Word.State k 3 := (freshRand 2 (BuildState.empty _ 3)).2
  let s₁ := (Word.shl 2 1 s₀).2
  let s₂ := (Word.xor 1 3 s₁).2
  let s₃ := (Word.shl 0 1 s₂).2
  let s₄ := (Word.shl 1 1 s₃).2
  let s₅ := (Word.shl 3 1 s₄).2
  let s₆ := (Word.xor 6 3 s₅).2
  let s₇ := (Word.and 5 8 s₆).2
  let s₈ := (Word.xor 3 7 s₇).2
  let s₉ := (Word.and 5 10 s₈).2
  let s₁₀ := (Word.xor 11 3 s₉).2
  let s₁₁ := (Word.xor 9 12 s₁₀).2
  let s₁₂ := (Word.and 7 6 s₁₁).2
  have h₀ : freshRand 2 (BuildState.empty (wordSignature k) (1 * 2 + 1)) = (2,s₀) := rfl
  have q₁ := emitL_run s₀ (.shl 1) [2] 0 rfl rfl (by decide)
  have h₁ : Word.shl 2 1 s₀ = (3,s₁) := q₁.1
  have q₂ := emitL_run s₁ .xor [1,3] 1 q₁.2 rfl (by decide)
  have h₂ : Word.xor 1 3 s₁ = (4,s₂) := q₂.1
  have q₃ := emitL_run s₂ (.shl 1) [0] 2 q₂.2 rfl (by decide)
  have h₃ : Word.shl 0 1 s₂ = (5,s₃) := q₃.1
  have q₄ := emitL_run s₃ (.shl 1) [1] 3 q₃.2 rfl (by decide)
  have h₄ : Word.shl 1 1 s₃ = (6,s₄) := q₄.1
  have q₅ := emitL_run s₄ (.shl 1) [3] 4 q₄.2 rfl (by decide)
  have h₅ : Word.shl 3 1 s₄ = (7,s₅) := q₅.1
  have q₆ := emitL_run s₅ .xor [6,3] 5 q₅.2 rfl (by decide)
  have h₆ : Word.xor 6 3 s₅ = (8,s₆) := q₆.1
  have q₇ := emitL_run s₆ .and [5,8] 6 q₆.2 rfl (by decide)
  have h₇ : Word.and 5 8 s₆ = (9,s₇) := q₇.1
  have q₈ := emitL_run s₇ .xor [3,7] 7 q₇.2 rfl (by decide)
  have h₈ : Word.xor 3 7 s₇ = (10,s₈) := q₈.1
  have q₉ := emitL_run s₈ .and [5,10] 8 q₈.2 rfl (by decide)
  have h₉ : Word.and 5 10 s₈ = (11,s₉) := q₉.1
  have q₁₀ := emitL_run s₉ .xor [11,3] 9 q₉.2 rfl (by decide)
  have h₁₀ : Word.xor 11 3 s₉ = (12,s₁₀) := q₁₀.1
  have q₁₁ := emitL_run s₁₀ .xor [9,12] 10 q₁₀.2 rfl (by decide)
  have h₁₁ : Word.xor 9 12 s₁₀ = (13,s₁₁) := q₁₁.1
  have q₁₂ := emitL_run s₁₁ .and [7,6] 11 q₁₁.2 rfl (by decide)
  have h₁₂ : Word.and 7 6 s₁₁ = (14,s₁₂) := q₁₂.1
  have q₁₃ := emitL_run s₁₂ .xor [13,14] 12 q₁₂.2 rfl (by decide)
  have h₁₃ : Word.xor 13 14 s₁₂ = (15,initial k) := q₁₃.1
  simp only [evenA2BBody, show shareId 2 0 0 = 0 from rfl, show shareId 2 0 1 = 1 from rfl,
    show randId 1 2 0 = 2 from rfl, BuildM.run', BuildM.bind_apply,
    h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃]

private def Info (s : Word.State k 3) (n : ℕ) : Prop :=
  s.size = n ∧ s.ok = true ∧ s.nextRand = 1

private theorem info_gate {s : Word.State k 3} {op : WordOp k} {args : List WireId} {n : ℕ}
    (hs : Info s n) (hl : args.length = (wordSignature k).Arity op)
    (hv : ∀ i ∈ args, i < 3 + n) : Info (emitL op args s).2 (n + 1) := by
  obtain ⟨t, e, ht, _⟩ := Word.run_emitL s op args hl (fun i hi => hs.1 ▸ hv i hi)
  rw [e]
  exact ⟨ht.size.trans (congrArg (· + 1) hs.1), ht.ok.trans hs.2.1, ht.rand.trans hs.2.2⟩

private theorem initial_info (k : ℕ) : Info (initial k) 13 := by
  simp only [initial, Word.shl, Word.xor, Word.and]
  iterate 13 refine info_gate ?_ rfl (by decide)
  exact ⟨rfl, rfl, rfl⟩

private theorem Safe.push {s t : Word.State k 3} {c : ℕ} {S : Finset (Fin 2)} {f : Ternary k}
    (hs : Safe s) (e : Word.Step s t 1 0 c)
    (v : ∀ a b r, valAt t (triple a b r) (3 + s.size) = f a b r)
    (hc : S.card ≤ 1) (hl : Loc S f)
    (h : ∀ a b r r' : BitVec k, r <<< 1 = r' <<< 1 → f a b r = f a b r') :
    Safe t := by
  constructor
  · intro i hi
    by_cases hi' : i < 3 + s.size
    · simp only [e.old _ _ hi']
      exact hs.loc i hi'
    rw [e.size] at hi
    rw [show i = 3 + s.size by omega]
    simp only [v]
    exact ⟨S, hc, hl⟩
  · intro i hi hn a b r r' hrr
    by_cases hi' : i < 3 + s.size
    · rw [e.old _ _ hi', e.old _ _ hi']
      exact hs.shift i hi' hn a b r r' hrr
    rw [e.size] at hi
    rw [show i = 3 + s.size by omega, v, v]
    exact h a b r r' hrr

private def live (n : ℕ) (a b r : BitVec k) := r <<< 1 ^^^ goubinU a b n

private def beforeShift (n : ℕ) (a b r : BitVec k) :=
  match n with
  | 0 => r
  | i + 1 => carryOut a b r i

private theorem beforeShift_eq (n : ℕ) (a b r : BitVec k) :
    beforeShift n a b r <<< 1 = live n a b r := by
  cases n with
  | zero => simp [beforeShift, live, goubinU]
  | succ i => exact carryOut_shift a b r i

private theorem beforeShift_tri (n : ℕ) (a b : BitVec k) :
    Triangular (beforeShift n a b) := by
  cases n with
  | zero => exact triangular_id
  | succ i => exact triangular_carryOut a b i

private theorem live_fst (n : ℕ) (g : BitVec k → BitVec k → BitVec k) :
    Loc {0} fun a b r => g a (live n a b r) :=
  (loc_first (fun a u => g a (u <<< 1)) (beforeShift n)
    fun a b => (beforeShift_tri n a b).bijective).of_eq
    fun a b r => congrArg (g a) (beforeShift_eq n a b r).symm

private theorem live_snd (n : ℕ) (g : BitVec k → BitVec k → BitVec k) :
    Loc {1} fun a b r => g b (live n a b r) :=
  (loc_second (fun b u => g b (u <<< 1)) (beforeShift n)
    fun a b => (beforeShift_tri n a b).bijective).of_eq
    fun a b r => congrArg (g b) (beforeShift_eq n a b r).symm

private def half (n : ℕ) (a b r : BitVec k) :=
  fixed a b r ^^^ (live n a b r &&& a) <<< 1

private theorem half_loc (n : ℕ) : Loc ∅ (half (k := k) n) := by
  refine (loc_none (· <<< 1)
    (fun a b r => act 1 a (bias a b r 0) (beforeShift n a b r))
    fun a b => (triangular_act (triangular_bias a b 0) (beforeShift_tri n a b) a
      (by decide : 0 < 1)).bijective).of_eq ?_
  intro a b r
  rw [act, beforeShift_eq, BitVec.shiftLeft_xor_distrib, BitVec.and_comm a]
  rfl

private theorem next_live (n : ℕ) (a b r : BitVec k) :
    half n a b r ^^^ (live n a b r &&& b) <<< 1 = live (n + 1) a b r := by
  rw [half, fixed, ← BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_xor_distrib,
    live, live, goubinU, ← BitVec.shiftLeft_xor_distrib, bias, act]
  congr 1
  generalize r <<< 1 = t
  generalize goubinU a b n = u
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases r[i] <;> cases t[i] <;> cases u[i] <;> rfl

private theorem first (s : Word.State k 3) (a b r : BitVec k) :
    valAt s (triple a b r) 0 = a :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => r) 0 0

private theorem second (s : Word.State k 3) (a b r : BitVec k) :
    valAt s (triple a b r) 1 = b :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => r) 0 1

private theorem loop (m n : ℕ) (s : Word.State k 3) (d : WireId) (hs : Safe s)
    (hd : d < 3 + s.size) (hw : 15 < 3 + s.size)
    (vd : ∀ a b r, valAt s (triple a b r) d = live n a b r)
    (vw : ∀ a b r, valAt s (triple a b r) 15 = fixed a b r) :
    ∃ z u, evenA2BLoopM 0 1 15 m d s = (z,u) ∧ Word.Step s u (6*m) 0 (2*m) ∧
      z < 3 + u.size ∧ Safe u ∧ ∀ a b r, valAt u (triple a b r) z = live (n + m) a b r := by
  induction m generalizing n s d with
  | zero => exact ⟨d, s, rfl, Word.Step.refl _, hd, hs, vd⟩
  | succ m ih =>
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s hd (show 0 < 3 + s.size by omega)
    have a₁ (a b r : BitVec k) :
        valAt s₁ (triple a b r) (3 + s.size) = live n a b r &&& a := by
      rw [v₁, vd, first]
    have l₁ := hs.push h₁ a₁ (by simp) (live_fst n (fun a z => z &&& a))
      (by intro a b r r' h; simp only [live, h])
    obtain ⟨s₂, e₂, h₂, v₂⟩ := Word.run_shl s₁ h₁.last 1
    have a₂ (a b r : BitVec k) :
        valAt s₂ (triple a b r) (3 + s₁.size) = (live n a b r &&& a) <<< 1 := by
      rw [v₂, a₁]
    have l₂ := l₁.push h₂ a₂ (by simp) (live_fst n (fun a z => (z &&& a) <<< 1))
      (by intro a b r r' h; simp only [live, h])
    have h₁₂ := h₁.trans h₂
    obtain ⟨s₃, e₃, h₃, v₃⟩ := Word.run_xor s₂ (h₁₂.valid hw) h₂.last
    have a₃ (a b r : BitVec k) :
        valAt s₃ (triple a b r) (3 + s₂.size) = half n a b r := by
      rw [v₃, h₁₂.old _ _ hw, vw, a₂, half]
    have l₃ := l₂.push h₃ a₃ (by simp) (half_loc n)
      (by intro a b r r' h; simp only [half, fixed_eq, partial_eq, live, h])
    have h₁₃ := h₁₂.trans h₃
    obtain ⟨s₄, e₄, h₄, v₄⟩ := Word.run_and s₃ (h₁₃.valid hd) (show 1 < 3 + s₃.size by omega)
    have a₄ (a b r : BitVec k) :
        valAt s₄ (triple a b r) (3 + s₃.size) = live n a b r &&& b := by
      rw [v₄, h₁₃.old _ _ hd, vd, second]
    have l₄ := l₃.push h₄ a₄ (by simp) (live_snd n (fun b z => z &&& b))
      (by intro a b r r' h; simp only [live, h])
    obtain ⟨s₅, e₅, h₅, v₅⟩ := Word.run_shl s₄ h₄.last 1
    have a₅ (a b r : BitVec k) :
        valAt s₅ (triple a b r) (3 + s₄.size) = (live n a b r &&& b) <<< 1 := by
      rw [v₅, a₄]
    have l₅ := l₄.push h₅ a₅ (by simp) (live_snd n (fun b z => (z &&& b) <<< 1))
      (by intro a b r r' h; simp only [live, h])
    have h₄₅ := h₄.trans h₅
    obtain ⟨s₆, e₆, h₆, v₆⟩ := Word.run_xor s₅ (h₄₅.valid h₃.last) h₅.last
    have a₆ (a b r : BitVec k) :
        valAt s₆ (triple a b r) (3 + s₅.size) = live (n + 1) a b r := by
      rw [v₆, h₄₅.old _ _ h₃.last, a₃, a₅, next_live]
    have l₆ := l₅.push h₆ a₆ (by simp) (live_fst (n + 1) (fun _ z => z))
      (by intro a b r r' h; simp only [live, h])
    have h := (h₁₃.trans h₄₅).trans h₆
    obtain ⟨z,u,eu,hu,hz,lu,vu⟩ := ih (n + 1) s₆ _ l₆ h₆.last (h.valid hw) a₆
      (fun a b r => (h.old _ _ hw).trans (vw a b r))
    refine ⟨z, u, ?_, (h.trans hu).cast (by omega) rfl (by omega), hz, lu, ?_⟩
    · simp only [evenA2BLoopM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, eu]
    · rw [show n + (m + 1) = n + 1 + m by omega]
      exact vu

private theorem run (k : ℕ) :
    ∃ z u, (evenA2BBody k).run' = ([[z,4]],u) ∧ Info u (14 + 6 * (k - 1)) ∧
      z < 3 + u.size ∧ z ≠ 2 ∧ Safe u ∧
      (∀ a b r, valAt u (triple a b r) z = a ^^^ live (k - 1) a b r) ∧
      (∀ a b r, valAt u (triple a b r) 4 = b ^^^ r <<< 1) ∧
      ∀ a b r, valAt u (triple a b r) 3 = r <<< 1 := by
  let s := initial k
  have h : Info s 13 := initial_info k
  have sz := h.1
  have hd : 3 < 3 + s.size := by omega
  have hb : 4 < 3 + s.size := by omega
  have hw : 15 < 3 + s.size := by omega
  have vd (a b r : BitVec k) : valAt s (triple a b r) 3 = live 0 a b r := by
    simp [live, goubinU]
    exact (values a b r).get 3 (by rw [List.length_map]; exact (by decide : 3 < 16))
  have vw (a b r : BitVec k) : valAt s (triple a b r) 15 = fixed a b r :=
    (values a b r).get 15 (by rw [List.length_map]; exact Nat.lt_succ_self _)
  have vb (a b r : BitVec k) : valAt s (triple a b r) 4 = b ^^^ r <<< 1 :=
    (values a b r).get 4 (by rw [List.length_map]; exact (by decide : 4 < 16))
  obtain ⟨d, t, et, ht, hd', ls, vt⟩ := loop (k - 1) 0 s 3 (initial_safe k) hd hw vd vw
  obtain ⟨u, eu, hu, vu⟩ := Word.run_xor t (show 0 < 3 + t.size by omega) hd'
  have vz (a b r : BitVec k) :
      valAt u (triple a b r) (3 + t.size) = a ^^^ live (k - 1) a b r := by
    rw [vu, first, vt, Nat.zero_add]
  refine ⟨3 + t.size, u, ?_, ⟨?_, ?_, ?_⟩, hu.last, by change 3 + t.size ≠ (2 : ℕ); omega,
    ls.push hu vz (by simp) (live_fst (k - 1) (· ^^^ ·))
      (by intro a b r r' hr; simp only [live, hr]), vz, ?_, ?_⟩
  · rw [split_body]
    change ((do
      let d ← evenA2BLoopM 0 1 15 (k - 1) 3
      let x ← Word.xor 0 d
      pure [[x,4]]) : Body k) s = _
    simp only [BuildM.bind_apply, et, eu, BuildM.pure_apply]
  · rw [hu.size, ht.size, sz]
    omega
  · rw [hu.ok, ht.ok, h.2.1]
  · rw [hu.rand, ht.rand, h.2.2]
  · intro a b r
    rw [hu.old _ _ (ht.valid hb), ht.old _ _ hb, vb]
  · intro a b r
    rw [hu.old _ _ (ht.valid hd), ht.old _ _ hd, vd]
    simp [live, goubinU]

end Carry

/-- All builder checks pass, including at width zero. -/
theorem evenA2B_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (evenA2BBody k) = true := by
  obtain ⟨z,u,e,h,hz,_⟩ := Carry.run k
  apply Word.buildOk_single e h.2.1 h.2.2 _ rfl
  intro a ha
  have ha : a = z ∨ a = 4 := by simpa using ha
  have sz := h.1
  rcases ha with rfl | rfl
  · exact hz
  · change 4 < 3 + u.size
    omega

/-- The circuit has thirteen initial gates, six per iteration and a final XOR. -/
theorem evenA2B_size_all (k : ℕ) : (evenA2B k).size = 14 + 6 * (k - 1) := by
  obtain ⟨z,u,e,h,_⟩ := Carry.run k
  change (evenA2BBody k).run'.2.size = _
  rw [e]
  exact h.1

/-- The gate count at positive widths. -/
theorem evenA2B_size (k : ℕ) (hk : 1 ≤ k) : (evenA2B k).size = 6 * k + 8 := by
  rw [evenA2B_size_all]
  omega

/-- The second share is the second input XOR the even mask. The first share
is its XOR with the sum. -/
theorem evenA2B_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((evenA2B k).toGadget (wordInterp k)).output x ρ 0 =
      ![(x 0 0 + x 0 1) ^^^ (x 0 1 ^^^ ρ 0 <<< 1), x 0 1 ^^^ ρ 0 <<< 1] := by
  obtain ⟨z,u,e,_,_,_,_,va,vb,_⟩ := Carry.run k
  refine (output_eq_valAt (evenA2BBody k) e x ρ).trans ?_
  rw [va, vb, add_eq_xor_goubinU _ _ (k - 1) (by omega)]
  simp only [Carry.live, BitVec.xor_assoc, BitVec.xor_comm, PINIConv.xor_left_comm,
    PINIConv.xor_cancel_left]

/-- The two Boolean shares decode to the sum of the two arithmetic shares. -/
theorem evenA2B_implements (k : ℕ) :
    Implements ((evenA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) fun s => s := by
  intro x ρ i
  rw [Subsingleton.elim i 0, evenA2B_output k x ρ]
  simp [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- Each internal wire has a simulation from at most one share index.
An output share uses its own index. -/
theorem evenA2B_isPINI_one (k : ℕ) : IsPINI ((evenA2B k).toGadget (wordInterp k)) 1 := by
  obtain ⟨z,u,e,_,_,_,hs,va,vb,_⟩ := Carry.run k
  exact isPINI_one_of_loc (evenA2BBody k) e hs.loc
    ((Carry.live_fst (k - 1) (· ^^^ ·)).of_eq va)
    ((loc_snd (fun b r => b ^^^ r <<< 1)).of_eq vb)

/-- The two-share A2B satisfies PINI at each order. -/
theorem evenA2B_isPINI (k t : ℕ) : IsPINI ((evenA2B k).toGadget (wordInterp k)) t :=
  IsPINI.each_order (n := 2) (evenA2B_isPINI_one k) t

/-- The even-mask A2B is admissible in the two-share circuit minimum. -/
theorem isPINIA2B_evenA2B (k : ℕ) : IsPINIA2B (evenA2B k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (evenA2B_buildOk k),
    evenA2B_implements k, evenA2B_isPINI_one k⟩

/-- The circuit attains the word minimum from width two onwards. -/
theorem evenA2B_minimum (hk : 2 ≤ k) :
    IsLeast {r | ∃ c : A2BCircuit k, IsPINIA2B c ∧ c.randCount = r} (evenA2B k).randCount :=
  a2b_minimum_of_one_word hk (isPINIA2B_evenA2B k) (evenA2B_randCount k)

/-- Every wire except input 2 depends on that input only through the shift. -/
theorem evenA2B_shiftInvariant (k : ℕ) : ShiftInvariant (evenA2BBody k).run'.2 := by
  obtain ⟨z,u,e,_,_,_,hs,_⟩ := Carry.run k
  rw [e]
  exact hs.shift

/-- Both outputs of the A2B are among the retained wires. -/
theorem evenA2B_kept (k : ℕ) : OutputsKept (evenA2BBody k) := by
  obtain ⟨z,u,e,_,_,hn,_⟩ := Carry.run k
  exact outputsKept_of_run _ e hn (by decide)

/-- The A2B gadget samples an even word. It retains every gate of the circuit. -/
def reducedA2B (k : ℕ) :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (EvenWord k) (KeptWire (evenA2B k).size) :=
  withEvenMask (evenA2BBody k) (evenA2B_kept k)

/-- The first gate of the A2B gadget contains the even mask itself. -/
theorem reducedA2B_mask (x : Fin 1 → Fin 2 → BitVec k) (m : EvenWord k) :
    (reducedA2B k).wire (maskWire (by rw [evenA2B_size_all]; omega)) x m = m.val := by
  refine withEvenMask_first (evenA2BBody k) _ _ ?_ x m
  obtain ⟨z,u,e,_,_,_,_,_,_,hv⟩ := Carry.run k
  rw [e]
  exact hv

/-- The A2B wire values agree on matching tapes. -/
theorem reducedA2B_wire (w : KeptWire (evenA2B k).size) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    (reducedA2B k).wire w x (shiftMask (ρ 0)) =
      ((evenA2B k).toGadget (wordInterp k)).wire w.val x ρ :=
  withEvenMask_wire _ _ (evenA2B_shiftInvariant k) w x ρ

/-- The gadget converts arithmetic shares to Boolean shares. -/
theorem reducedA2B_implements (k : ℕ) :
    Implements (reducedA2B k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s :=
  withEvenMask_implements (evenA2BBody k) _ (evenA2B_implements k)

/-- The smaller tape preserves PINI for every order. -/
theorem reducedA2B_isPINI (k t : ℕ) : IsPINI (reducedA2B k) t :=
  withEvenMask_isPINI _ _ (evenA2B_shiftInvariant k) (evenA2B_isPINI_one k) t

/-- The A2B gadget attains the sharp minimum over all two-share 1-PINI A2B
gadgets with nonempty finite randomness. -/
theorem reducedA2B_optimal (k : ℕ) :
    (evenA2B k).size = 14 + 6 * (k - 1) ∧
    Implements (reducedA2B k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) ∧
    IsPINI (reducedA2B k) 1 ∧ Fintype.card (EvenWord k) = 2 ^ (k - 1) ∧
    ∀ (R W : Type) [Fintype R] [Nonempty R] [DecidableEq W]
      (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
      Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) →
        IsPINI G 1 → Fintype.card (EvenWord k) ≤ Fintype.card R := by
  refine ⟨evenA2B_size_all k, reducedA2B_implements k, reducedA2B_isPINI k 1, card_even k, ?_⟩
  intro R W _ _ _ G hG hp
  rw [card_even, ← pow_one (2 ^ (k - 1) : ℕ)]
  exact (isLeast_card_isPINI_a2b 1 k).2
    ⟨R, W, inferInstance, inferInstance, inferInstance, G, hG, hp, rfl⟩

end Masking.PINIJoined
