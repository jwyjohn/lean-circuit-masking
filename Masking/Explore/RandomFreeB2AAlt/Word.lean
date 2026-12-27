/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2AAlt.Conversion
public import Masking.Explore.RandomFreeB2AAlt.Completeness
import Masking.Circuit.Execution
import Mathlib.Tactic.FinCases

/-!
# A word circuit with no fresh randomness

The circuit stores the low bits of the first output together. Every shift acts on
one share or on a completed prefix. After isolation, the selector, data, arms and
their XOR use only position `i+1`.

For arbitrary valid output pairs, a separate existence proof implements each
reachable bit in position zero. It packs the bits of each independent word in order.
-/

@[expose] public section

namespace Masking
namespace RandomFreeB2AAlt

open Cslib.Circuits

variable {k : ℕ}

/-- A word computation with two input wires and one result wire. -/
abbrev Action (k : ℕ) := BuildM (wordSignature k) 2 WireId

/-- Shift the full word left once, then isolate the position selected by the mask. -/
def move (x m : WireId) : Action k := do
  let y ← Word.shl x 1
  Word.and y m

/-- Compute bit `i+1` and add it to the completed low bits. -/
def extend (i : ℕ) (prev : WireId) : Action k := do
  let m ← Word.const (BitVec.twoPow k (i+1))
  let sel ← move 0 m
  let other ← move 1 m
  let old ← move prev m
  let pad ← Word.and 0 m
  let t ← Word.xor other pad
  let u ← Word.xor old pad
  let g ← Word.and sel t
  let neg ← Word.xor sel m
  let h ← Word.and neg u
  let out ← Word.xor g h
  Word.xor prev out

/-- Compute the requested number of low output bits. -/
def collect (k : ℕ) : ℕ → Action k
  | 0 => Word.const 0
  | 1 => do
    let m ← Word.const (BitVec.twoPow k 0)
    Word.and 0 m
  | i + 2 => do
    let prev ← collect k (i+1)
    extend i prev

/-- Build the first share in increasing bit order. The second input passes through. -/
def wordBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId)) := do
  let x ← collect k k
  pure [[x, 1]]

/-- The conversion circuit in the library's word basis. -/
def wordCircuit (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 (wordBody k)

/-- The circuit has no random inputs. -/
theorem wordCircuit_randCount (k : ℕ) : (wordCircuit k).randCount = 0 := rfl

private abbrev Value (k : ℕ) := WireFn k (BitVec k)
private abbrev State (k : ℕ) := Word.State k 2
private abbrev first : Value k := fun a _ => a
private abbrev second : Value k := fun _ b => b

private def low (n : ℕ) : Value k :=
  fun a b => ((goubinPhi a b).setWidth n).setWidth k

private def cell (i : ℕ) (v : Bool) : BitVec k := if v then BitVec.twoPow k i else 0

private def place (i : ℕ) (f : BitFn k) : Value k := fun a b => cell i (f a b)

private theorem low_safe (n : ℕ) : Independent (low (k := k) n) :=
  (phi_valid k).2.1.map (fun x => (x.setWidth n).setWidth k)

private theorem low_bit {i n : ℕ} (hi : i < k) (hn : i < n) (a b : BitVec k) :
    (low n a b).getLsbD i = bit goubinPhi i a b := by
  simp only [low, bit, BitVec.getLsbD_setWidth, hi, hn, decide_true, Bool.true_and]

private theorem cell_xor (i : ℕ) (u v : Bool) :
    cell (k := k) i u ^^^ cell i v = cell i (u ^^ v) := by
  cases u <;> cases v <;> simp [cell]

private theorem cell_and (i : ℕ) (u v : Bool) :
    cell (k := k) i u &&& cell i v = cell i (u && v) := by
  cases u <;> cases v <;> simp [cell]

private theorem isolate (x : BitVec k) (i : ℕ) :
    x &&& BitVec.twoPow k i = cell i (x.getLsbD i) := by
  ext j hj
  by_cases h : j = i
  · subst j
    cases he : x[i] <;> simp [cell, BitVec.getLsbD_eq_getElem hj, he]
  · by_cases he : x.getLsbD i = true <;> simp [cell, he, h]

private def lowBits (f : Value k) (n : ℕ) : Value k :=
  fun a b => ((f a b).setWidth n).setWidth k

private theorem lowBits_succ (f : Value k) {j : ℕ} (hj : j < k) (a b : BitVec k) :
    lowBits f j a b ^^^ place j (bit f j) a b = lowBits f (j+1) a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [place, bit, ← isolate, lowBits, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_twoPow, BitVec.getLsbD_setWidth, hj, hi, decide_true, Bool.true_and]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne', Nat.lt_succ_of_lt h]
  · simp
  · simp [h.ne, Nat.not_lt.mpr h.le, Nat.not_lt.mpr h]

private theorem low_succ {j : ℕ} (hj : j < k) (a b : BitVec k) :
    low j a b ^^^ place j (bit goubinPhi j) a b = low (j+1) a b :=
  lowBits_succ goubinPhi hj a b

private def read (s : State k) (w : WireId) : Value k :=
  fun a b => Word.valAt s ![a,b] w

private def Safe (s : State k) : Prop :=
  ∀ w, w < 2 + s.size → Independent (read s w)

private structure Holds (s : State k) (w : WireId) (f : Value k) : Prop where
  valid : w < 2 + s.size
  value : ∀ a b, read s w a b = f a b

private def Runs (s : State k) (code : Action k) (g d : ℕ) (f : Value k) : Prop :=
  ∃ w t, code s = (w,t) ∧ Word.Step s t g 0 d ∧ Safe t ∧ Holds t w f

variable {s t : BuildState (wordSignature k) 2} {w u : WireId}
variable {f x y : WireFn k (BitVec k)} {g d : ℕ}

private theorem holds_first (s : State k) : Holds s 0 first := by
  refine ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _), fun a b => ?_⟩
  rw [read, Word.valAt_input _ _ _ (by decide)]
  rfl

private theorem holds_second (s : State k) : Holds s 1 second := by
  refine ⟨Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right _ _), fun a b => ?_⟩
  rw [read, Word.valAt_input _ _ _ (by decide)]
  rfl

private theorem Holds.after (h : Holds s w f) (e : Word.Step s t g 0 d) : Holds t w f :=
  ⟨e.valid h.valid, fun a b => (e.old _ w h.valid).trans (h.value a b)⟩

private theorem Holds.safe (h : Holds s w f) (hs : Safe s) : Independent f := by
  rw [← show read s w = f from funext fun a => funext (h.value a)]
  exact hs w h.valid

private theorem finishGate {code : Action k} (hs : Safe s)
    (e : code s = (2 + s.size, t)) (h : Word.Step s t 1 0 d)
    (hf : Independent f) (v : ∀ a b, read t (2 + s.size) a b = f a b) :
    Runs s code 1 d f := by
  refine ⟨_, _, e, h, ?_, h.last, v⟩
  intro i hi
  by_cases he : i < 2 + s.size
  · have eq : read t i = read s i := funext fun _ => funext fun _ => h.old _ i he
    rw [eq]
    exact hs i he
  · rw [h.size] at hi
    rw [show i = 2 + s.size by omega, show read t (2 + s.size) = f from
      funext fun a => funext (v a)]
    exact hf

private theorem run_const (hs : Safe s) (c : BitVec k) :
    Runs s (Word.const c) 1 0 (fun _ _ => c) := by
  obtain ⟨t, e, h, v⟩ := Word.run_const s c
  exact finishGate hs e h (fun _ _ => .refl _) (fun a b => v ![a,b])

private theorem run_and (hs : Safe s) (hx : Holds s w x) (hy : Holds s u y)
    (hf : Independent f) (he : ∀ a b, x a b &&& y a b = f a b) :
    Runs s (Word.and w u) 1 1 f := by
  obtain ⟨t, e, h, v⟩ := Word.run_and s hx.valid hy.valid
  refine finishGate hs e h hf fun a b => (v ![a,b]).trans ?_
  exact (congrArg₂ (· &&& ·) (hx.value a b) (hy.value a b)).trans (he a b)

private theorem run_xor (hs : Safe s) (hx : Holds s w x) (hy : Holds s u y)
    (hf : Independent f) (he : ∀ a b, x a b ^^^ y a b = f a b) :
    Runs s (Word.xor w u) 1 0 f := by
  obtain ⟨t, e, h, v⟩ := Word.run_xor s hx.valid hy.valid
  refine finishGate hs e h hf fun a b => (v ![a,b]).trans ?_
  exact (congrArg₂ (· ^^^ ·) (hx.value a b) (hy.value a b)).trans (he a b)

private theorem run_move {i : ℕ} (hi : i+1 < k) (hs : Safe s) (hx : Holds s w x)
    (hm : Holds s u (fun _ _ => BitVec.twoPow k (i+1))) :
    Runs s (move w u) 2 1 (place (i+1) (bit x i)) := by
  obtain ⟨t, e, h, v⟩ := Word.run_shl s hx.valid 1
  have hs' := finishGate hs e h ((hx.safe hs).map (· <<< 1)) (by
    intro a b
    rw [read, v, ← hx.value a b]
    rfl)
  obtain ⟨z, t, ez, hz, safe, vz⟩ := hs'
  have hp : Independent (place (i+1) (bit x i)) :=
    (hx.safe hs).map (fun a => cell (i+1) (a.getLsbD i))
  obtain ⟨r, u', er, hr, sr, vr⟩ := run_and safe vz (hm.after hz) hp (by
    intro a b
    rw [isolate, BitVec.getLsbD_shiftLeft]
    simp [place, bit, hi])
  refine ⟨r, u', ?_, hz.trans hr, sr, vr⟩
  simp only [move, BuildM.bind_apply, ez, er]

private theorem place_safe (i : ℕ) {z : BitFn k} (h : Independent z) :
    Independent (place i z) := h.map (cell i)

private theorem run_extend {i : ℕ} (hi : i+1 < k) (hs : Safe s)
    (prev : Holds s w (low (i+1))) : Runs s (extend i w) 15 6 (low (i+2)) := by
  have take := take_independent hi
  have keep := keep_independent hi
  have padSafe : Independent (place (i+1) (left (k := k) (i+1))) :=
    place_safe _ (Reachable.leftBit _ hi).independent
  have takeSafe : Independent (place (i+1) (takeData (k := k) i)) :=
    place_safe _ (take.map Prod.snd)
  have keepSafe : Independent (place (i+1) (keepData (k := k) i)) :=
    place_safe _ (keep.map Prod.snd)
  have gSafe : Independent (place (i+1) (takeArm (k := k) i)) :=
    place_safe _ (take.map (fun z => z.1 && z.2))
  have negSafe : Independent (k := k) (place (i+1) (fun a b => !left i a b)) :=
    place_safe _ (take.map (fun z => !z.1))
  have hSafe : Independent (place (i+1) (keepArm (k := k) i)) :=
    place_safe _ (keep.map (fun z => !z.1 && z.2))
  obtain ⟨m, s₁, e₁, h₁, safe₁, vm⟩ := run_const hs (BitVec.twoPow k (i+1))
  obtain ⟨a, s₂, e₂, h₂, safe₂, va⟩ := run_move hi safe₁ (holds_first _) vm
  obtain ⟨b, s₃, e₃, h₃, safe₃, vb⟩ := run_move hi safe₂ (holds_second _) (vm.after h₂)
  have h₂₃ := h₂.trans h₃
  obtain ⟨c, s₄, e₄, h₄, safe₄, vc⟩ := run_move hi safe₃
    (prev.after (h₁.trans h₂₃)) (vm.after h₂₃)
  have old : bit (low (k := k) (i+1)) i = bit goubinPhi i :=
    funext fun x => funext (low_bit (by omega) (Nat.lt_succ_self i) x)
  rw [old] at vc
  have vm₄ := vm.after (h₂₃.trans h₄)
  obtain ⟨p, s₅, e₅, h₅, safe₅, vp⟩ := run_and safe₄ (holds_first _) vm₄ padSafe
    (fun x _ => isolate x (i+1))
  obtain ⟨t, s₆, e₆, h₆, safe₆, vt⟩ := run_xor safe₅ (vb.after (h₄.trans h₅)) vp takeSafe
    (fun x y => cell_xor (i+1) (right i x y) (left (i+1) x y))
  obtain ⟨u, s₇, e₇, h₇, safe₇, vu⟩ := run_xor safe₆ (vc.after (h₅.trans h₆)) (vp.after h₆)
    keepSafe (fun x y => cell_xor (i+1) (bit goubinPhi i x y) (left (i+1) x y))
  have h₅₇ := (h₅.trans h₆).trans h₇
  have va₇ := va.after ((h₃.trans h₄).trans h₅₇)
  obtain ⟨g, s₈, e₈, h₈, safe₈, vg⟩ := run_and safe₇ va₇ (vt.after h₇) gSafe
    (fun x y => cell_and (i+1) (left i x y) (takeData i x y))
  obtain ⟨n, s₉, e₉, h₉, safe₉, vn⟩ := run_xor safe₈ (va₇.after h₈)
    (vm₄.after (h₅₇.trans h₈)) negSafe (by
      intro x y
      change cell (k := k) (i+1) (left i x y) ^^^ cell (i+1) true = cell (i+1) (!left i x y)
      rw [cell_xor, Bool.xor_true])
  obtain ⟨h, s₁₀, e₁₀, h₁₀, safe₁₀, vh⟩ := run_and safe₉ vn (vu.after (h₈.trans h₉)) hSafe
    (fun x y => cell_and (i+1) (!left i x y) (keepData i x y))
  have outSafe := place_safe (i+1) (bit_reachable hi).independent
  obtain ⟨out, s₁₁, e₁₁, h₁₁, safe₁₁, vo⟩ :=
    run_xor safe₁₀ (vg.after (h₉.trans h₁₀)) vh outSafe (by
      rw [bit_succ hi]
      exact fun x y => cell_xor _ (takeArm i x y) (keepArm i x y))
  have before := (((h₁.trans h₂₃).trans h₄).trans h₅₇).trans
    ((h₈.trans h₉).trans (h₁₀.trans h₁₁))
  obtain ⟨z, s₁₂, e₁₂, h₁₂, safe₁₂, vz⟩ :=
    run_xor safe₁₁ (prev.after before) vo (low_safe (i+2)) (low_succ hi)
  refine ⟨z, s₁₂, ?_, before.trans h₁₂, safe₁₂, vz⟩
  simp only [extend, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂]

private def gates : ℕ → ℕ
  | 0 => 1
  | i+1 => 2 + 15*i

private def nonlinear : ℕ → ℕ
  | 0 => 0
  | i+1 => 1 + 6*i

private theorem low_zero : low (k := k) 0 = fun _ _ => 0 := by
  funext a b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [low]

private theorem run_collect (hs : Safe s) (n : ℕ) (hn : n ≤ k) :
    Runs s (collect k n) (gates n) (nonlinear n) (low n) := by
  induction n with
  | zero =>
    rw [low_zero]
    exact run_const hs _
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨m, t, em, hm, st, vm⟩ := run_const hs (BitVec.twoPow k 0)
      obtain ⟨z, u, ez, hz, su, vz⟩ :=
        run_and st (holds_first _) vm (low_safe 1) (by
          intro a b
          have h := low_succ (show 0 < k from hn) a b
          simp [low_zero, bit_zero hn] at h
          exact (isolate a 0).trans h)
      refine ⟨z, u, ?_, hm.trans hz, su, vz⟩
      simp only [collect, BuildM.bind_apply, em, ez]
    | succ i =>
      obtain ⟨p, t, ep, hp, st, vp⟩ := ih (by omega)
      obtain ⟨z, u, ez, hz, su, vz⟩ := run_extend hn st vp
      refine ⟨z, u, ?_, (hp.trans hz).cast ?_ rfl ?_, su, vz⟩
      · simp only [collect, BuildM.bind_apply, ep, ez]
      · simp only [gates]
        omega
      · simp only [nonlinear]
        omega

private theorem empty_safe (k : ℕ) : Safe (BuildState.empty (wordSignature k) 2) := by
  let s := BuildState.empty (wordSignature k) 2
  change Safe s
  intro i hi
  change i < 2 at hi
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rw [show read s 0 = first from funext fun a => funext ((holds_first s).value a)]
    exact first_independent k
  · rw [show read s 1 = second from funext fun a => funext ((holds_second s).value a)]
    exact second_independent k

private theorem body_run (k : ℕ) :
    ∃ w t, (wordBody k).run' = ([[w,1]], t) ∧ t.size = gates k ∧
      t.ok = true ∧ t.nextRand = 0 ∧ Safe t ∧ Holds t w goubinPhi ∧
      countOps t.program (fun op => !op.IsXorAffine) = nonlinear k := by
  let s := BuildState.empty (wordSignature k) 2
  have hs : Safe s := empty_safe k
  obtain ⟨w, t, e, h, st, v⟩ := run_collect hs k le_rfl
  have hl : low (k := k) k = goubinPhi := by funext a b; simp [low]
  rw [hl] at v
  refine ⟨w, t, ?_, ?_, h.ok, h.rand, st, v, ?_⟩
  · change (wordBody k) s = _
    simp only [wordBody, BuildM.bind_apply, e, BuildM.pure_apply]
  · rw [h.size]
    exact Nat.zero_add _
  · rw [h.cost]
    exact Nat.zero_add _

/-- The builder accepts the circuit at every width. -/
theorem wordCircuit_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 0 (wordBody k) = true := by
  obtain ⟨w, t, e, _, ok, rand, _, v, _⟩ := body_run k
  apply Word.buildOk_single e ok rand _ rfl
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact v.valid
  · exact (holds_second t).valid

/-- Width zero costs one constant. The first bit costs two gates and each later bit costs fifteen. -/
theorem wordCircuit_size (k : ℕ) :
    (wordCircuit k).size = if k = 0 then 1 else 2 + 15 * (k-1) := by
  obtain ⟨w, t, e, h, _⟩ := body_run k
  change (wordBody k).run'.2.size = _
  rw [e]
  change t.size = _
  rw [h]
  cases k <;> simp [gates]

/-- The `xorNonlinearCount` is zero at width zero. It counts one operation for the
first bit and six for each later bit. Inspection of the builder identifies these as ANDs. -/
theorem wordCircuit_xorNonlinearCount (k : ℕ) :
    (wordCircuit k).xorNonlinearCount = if k = 0 then 0 else 1 + 6 * (k-1) := by
  obtain ⟨_, t, e, _, _, _, _, _, h⟩ := body_run k
  change countOps (wordBody k).run'.2.program (fun op => !op.IsXorAffine) = _
  rw [e]
  change countOps t.program _ = _
  rw [h]
  cases k <;> simp [nonlinear]

private theorem inputs_eq (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    Word.inputs x ρ = ![x 0 0, x 0 1] := by
  funext i
  fin_cases i <;> rfl

/-- The circuit produces the difference and the preserved second share. -/
theorem wordCircuit_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    ((wordCircuit k).toGadget (wordInterp k)).output x ρ 0 =
      ![goubinPhi (x 0 0) (x 0 1), x 0 1] := by
  obtain ⟨w, t, e, _, _, _, _, v, _⟩ := body_run k
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans ?_
  rw [inputs_eq, List.map_cons, List.map_cons, List.map_nil]
  change [read t w (x 0 0) (x 0 1), read t 1 (x 0 0) (x 0 1)] = _
  rw [v.value, (holds_second t).value]
  rfl

/-- The circuit converts XOR masking to addition modulo `2^k`. -/
theorem wordCircuit_implements (k : ℕ) :
    Implements ((wordCircuit k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, wordCircuit_output k x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, goubinPhi_add]

private abbrev Samples (s : Fin 1 → BitVec k) :=
  ((i : Fin 1) → (xorEncoding 2 k).Sharing (s i)) × (Fin 0 → BitVec k)

private def samples (s : Fin 1 → BitVec k) : BitVec k ≃ Samples s where
  toFun a := (fun i => ⟨![a, a ^^^ s i], by
    simp [xorEncoding, xorSum_two, ← BitVec.xor_assoc]⟩, Fin.elim0)
  invFun p := (p.1 0).1 0
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun j => Fin.elim0 j)
    rw [Subsingleton.elim i 0]
    funext j
    fin_cases j
    · rfl
    · have h : xorSum (p.1 0).1 = s 0 := (p.1 0).2
      rw [xorSum_two] at h
      change (p.1 0).1 0 ^^^ s 0 = (p.1 0).1 1
      simpa [← BitVec.xor_assoc] using congrArg ((p.1 0).1 0 ^^^ ·) h.symm

private abbrev Body (k : ℕ) := BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId))

private theorem wire_safe_of_body (body : Body k) (safe : Safe body.run'.2)
    (w : Option (Wire 2 body.run'.2.size)) :
    Independent (fun a b =>
      ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)).wire w
        (fun _ => ![a,b]) Fin.elim0) := by
  cases w with
  | none => exact fun _ _ => .refl _
  | some w =>
    have valid : Wire.toId w < 2 + body.run'.2.size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    have eq : (fun a b =>
        ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)).wire
          (some w) (fun _ => ![a,b]) Fin.elim0) = read body.run'.2 (Wire.toId w) := by
      funext a b
      have e := Word.wire_val (o := 2) body (fun _ => ![a,b]) Fin.elim0 (Wire.toId w)
      rw [resolve_toId, inputs_eq] at e
      exact e
    exact (congrArg Independent eq).mpr (safe _ valid)

private theorem wire_safe (w : Option (Wire 2 (wordBody k).run'.2.size)) :
    Independent (fun a b =>
      ((wordCircuit k).toGadget (wordInterp k)).wire w (fun _ => ![a,b]) Fin.elim0) := by
  apply wire_safe_of_body (wordBody k) _ w
  obtain ⟨_, _, e, _, _, _, st, _⟩ := body_run k
  rw [e]
  exact st

private theorem secure_of_wires (body : Body k)
    (safe : ∀ w, Independent (fun a b =>
      ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)).wire w
        (fun _ => ![a,b]) Fin.elim0)) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k))
      (xorEncoding 2 k) 1 := by
  let G := (MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)
  apply isProbingSecure_one_of_wire
  intro w s t
  let obs (r : Fin 1 → BitVec k) (p : Samples r) :=
    G.wire w (fun i => (p.1 i).1) p.2
  have eq (r : Fin 1 → BitVec k) : obs r ∘ samples r = fun a =>
      G.wire w (fun _ => ![a, a ^^^ r 0]) Fin.elim0 := by
    funext a
    have he : (fun i => ((samples r a).1 i).1) = fun _ => ![a, a ^^^ r 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    simp only [Function.comp_apply, obs, he]
    rfl
  have mid : SameDist (obs s ∘ samples s) (obs t ∘ samples t) := by
    rw [eq, eq]
    exact safe w (s 0) (t 0)
  exact ((sameDist_comp_equiv (samples s) (obs s)).symm.trans mid).trans
    (sameDist_comp_equiv (samples t) (obs t))

/-- One probe on any complete word has the same distribution for every secret. -/
theorem wordCircuit_isProbingSecure (k : ℕ) :
    IsProbingSecure ((wordCircuit k).toGadget (wordInterp k)) (xorEncoding 2 k) 1 :=
  secure_of_wires (wordBody k) wire_safe

/-! ### Realising arbitrary valid pairs -/

-- A derivation can extend any safe prefix of a program without fresh inputs.
private def Builds (f : Value k) : Prop :=
  ∀ s : State k, Safe s → ∃ code g d, Runs s code g d f

private theorem builds_const (c : BitVec k) : Builds (fun _ _ => c) :=
  fun _ hs => ⟨_, _, _, run_const hs c⟩

private theorem Builds.combine (hx : Builds x) (hy : Builds y)
    (op : WireId → WireId → Action k) (g d : ℕ)
    (step : ∀ {s : State k} {w u : WireId}, Safe s → Holds s w x → Holds s u y →
      Runs s (op w u) g d f) : Builds f := by
  intro s hs
  obtain ⟨cx, gx, dx, a, t, ex, hx', st, vx⟩ := hx s hs
  obtain ⟨cy, gy, dy, b, r, ey, hy', sr, vy⟩ := hy t st
  obtain ⟨c, v, e, h, sv, vc⟩ := step sr (vx.after hy') vy
  refine ⟨(do let p ← cx; let q ← cy; op p q), _, _, c, v, ?_, (hx'.trans hy').trans h, sv, vc⟩
  simp only [BuildM.bind_apply, ex, ey, e]

private theorem Builds.xor (hx : Builds x) (hy : Builds y)
    (hf : Independent f) (he : ∀ a b, x a b ^^^ y a b = f a b) : Builds f :=
  hx.combine hy Word.xor 1 0 (fun hs h₁ h₂ => run_xor hs h₁ h₂ hf he)

private theorem Builds.and (hx : Builds x) (hy : Builds y)
    (hf : Independent f) (he : ∀ a b, x a b &&& y a b = f a b) : Builds f :=
  hx.combine hy Word.and 1 1 (fun hs h₁ h₂ => run_and hs h₁ h₂ hf he)

private theorem builds_input (i : ℕ) (w : WireId)
    (hw : ∀ s : State k, Holds s w x) : Builds (place 0 (bit x i)) := by
  have shift : Builds (fun a b => x a b >>> i) := by
    intro s hs
    have hx := hw s
    obtain ⟨t, e, h, v⟩ := Word.run_emitL s (.shr i) [w] rfl (by simp [Word.Valid, hx.valid])
    refine ⟨Word.shr w i, 1, 0, finishGate hs e h ((hx.safe hs).map (· >>> i)) ?_⟩
    intro a b
    exact (v ![a,b]).trans (congrArg (fun z : BitVec k => z >>> i) (hx.value a b))
  have safe := (hw _).safe (empty_safe k)
  apply shift.and (builds_const (BitVec.twoPow k 0))
    (place_safe _ (safe.map (·.getLsbD i)))
  intro a b
  rw [isolate, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  rfl

private theorem builds_flip {p : BitFn k} (hp : Builds (place 0 p)) (hi : Independent p)
    (c : Bool) : Builds (place 0 (fun a b => p a b ^^ c)) :=
  hp.xor (builds_const (cell 0 c)) (place_safe _ (hi.map (· ^^ c)))
    (fun a b => cell_xor 0 (p a b) c)

private def literal (use neg x : Bool) : Bool := (use && x) ^^ neg

private theorem builds_literal {p : BitFn k} (hp : Builds (place 0 p)) (hi : Independent p)
    (use neg : Bool) : Builds (place 0 (fun a b => literal use neg (p a b))) := by
  cases use
  · simp only [literal, Bool.false_and, Bool.false_xor]
    exact builds_const (cell 0 neg)
  · simpa [literal] using builds_flip hp hi neg

-- A binary table is AND or XOR with optional input constants and complements.
private def join (parity x y : Bool) := if parity then x ^^ y else x && y

private theorem normal_form (op : Bool → Bool → Bool) :
    ∃ parity u v m n c : Bool, ∀ a b,
      op a b = (join parity (literal u m a) (literal v n b) ^^ c) := by
  simp only [Bool.forall_bool]
  cases op false false <;> cases op false true <;> cases op true false <;>
    cases op true true <;> decide

private theorem builds_table {p q : BitFn k} (op : Bool → Bool → Bool)
    (hp : Builds (place 0 p)) (hq : Builds (place 0 q)) (ip : Independent p)
    (iq : Independent q) (hi : Independent (gate op p q)) : Builds (place 0 (gate op p q)) := by
  obtain ⟨parity, u, v, m, n, c, he⟩ := normal_form op
  let l := fun a b => literal u m (p a b)
  let r := fun a b => literal v n (q a b)
  let z := fun a b => join parity (l a b) (r a b)
  have eq : gate op p q = fun a b => z a b ^^ c := funext fun a => funext fun b => he _ _
  have iz : Independent z := by
    rw [eq] at hi
    simpa [Bool.xor_assoc] using hi.map (· ^^ c)
  have hl := builds_literal hp ip u m
  have hr := builds_literal hq iq v n
  have hz : Builds (place 0 z) := by
    cases parity
    · exact hl.and hr (place_safe _ iz) (fun a b => cell_and 0 (l a b) (r a b))
    · exact hl.xor hr (place_safe _ iz) (fun a b => cell_xor 0 (l a b) (r a b))
  rw [eq]
  exact builds_flip hz iz c

private theorem builds_bit {p : BitFn k} (h : Reachable p) : Builds (place 0 p) := by
  induction h with
  | leftBit i _ => exact builds_input i 0 holds_first
  | rightBit i _ => exact builds_input i 1 holds_second
  | combine op h₁ h₂ hi ih₁ ih₂ =>
    exact builds_table op ih₁ ih₂ h₁.independent h₂.independent hi

private theorem builds_position {p : BitFn k} (h : Reachable p) (i : ℕ) :
    Builds (place i p) := by
  intro s hs
  obtain ⟨c, g, d, w, t, e, step, st, hw⟩ := builds_bit h s hs
  obtain ⟨r, er, hr, vr⟩ := Word.run_shl t hw.valid i
  have val (a b : BitVec k) : read r (2 + t.size) a b = place i p a b := by
    rw [read, vr]
    change read t w a b <<< i = _
    rw [hw.value]
    cases bitVal : p a b <;> simp [place, bitVal, cell, BitVec.twoPow]
  obtain ⟨z, u, ez, hz, su, vz⟩ := finishGate st er hr (place_safe i h.independent) val
  refine ⟨(do let v ← c; Word.shl v i), _, _, z, u, ?_, step.trans hz, su, vz⟩
  simp only [BuildM.bind_apply, e, ez]

private theorem builds_word (hi : Independent f) (hr : ∀ i < k, Reachable (bit f i)) :
    Builds f := by
  have build (n : ℕ) (hn : n ≤ k) : Builds (lowBits f n) := by
    induction n with
    | zero =>
      have zero : lowBits f 0 = fun _ _ => 0 := by
        funext a b
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp [lowBits]
      rw [zero]
      exact builds_const _
    | succ i ih =>
      exact (ih (by omega)).xor (builds_position (hr i hn) i)
        (hi.map (fun z => (z.setWidth (i+1)).setWidth k)) (lowBits_succ f hn)
  have full : lowBits f k = f := by funext a b; simp [lowBits]
  exact full ▸ build k le_rfl

private theorem builds_pair (hx : Builds x) (hy : Builds y) :
    ∃ (body : Body k) (w u : WireId) (t : State k), body.run' = ([[w,u]], t) ∧
      t.ok = true ∧ t.nextRand = 0 ∧ Safe t ∧ Holds t w x ∧ Holds t u y := by
  obtain ⟨cx, gx, dx, w, t, ex, sx, st, vx⟩ := hx _ (empty_safe k)
  obtain ⟨cy, gy, dy, u, r, ey, sy, sr, vy⟩ := hy t st
  have h := sx.trans sy
  refine ⟨(do let a ← cx; let b ← cy; pure [[a,b]]), w, u, r,
    ?_, h.ok, h.rand, sr, vx.after sy, vy⟩
  simp only [BuildM.run', BuildM.bind_apply, ex, ey, BuildM.pure_apply]

/-- Every valid ordered pair has a word circuit with no random inputs. The builder
accepts it, both output functions are exact and every single word probe is secure. -/
theorem ValidPair.exists_wordCircuit (h : ValidPair x y) :
    ∃ body : BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId)),
      MaskedCircuit.buildOk 1 2 2 1 0 body = true ∧
      let c := MaskedCircuit.build 1 2 2 1 0 body
      let G := c.toGadget (wordInterp k)
      c.randCount = 0 ∧
      (∀ a (ρ : Fin 0 → BitVec k), G.output a ρ 0 = ![x (a 0 0) (a 0 1), y (a 0 0) (a 0 1)]) ∧
      Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
      IsProbingSecure G (xorEncoding 2 k) 1 := by
  have bits := ((conversion_iff_valid x y).mpr h).2
  have hx := builds_word h.2.1 (fun i hi => (bits i hi).1)
  have hy := builds_word h.2.2 (fun i hi => (bits i hi).2)
  obtain ⟨body, w, u, t, e, ok, rand, safe, vx, vy⟩ := builds_pair hx hy
  let G := (MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)
  have out (a : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
      G.output a ρ 0 = ![x (a 0 0) (a 0 1), y (a 0 0) (a 0 1)] := by
    apply List.ofFn_injective
    refine (Word.output_list (o := 2) e rfl a ρ 0).trans ?_
    rw [inputs_eq, List.map_cons, List.map_cons, List.map_nil]
    change [read t w (a 0 0) (a 0 1), read t u (a 0 0) (a 0 1)] = _
    rw [vx.value, vy.value]
    rfl
  refine ⟨body, Word.buildOk_single e ok rand ?_ rfl, rfl, out, ?_, ?_⟩
  · simp [Word.Valid, vx.valid, vy.valid]
  · intro a ρ i
    rw [Subsingleton.elim i 0, out a ρ]
    simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, h.1]
  · apply secure_of_wires body
    apply wire_safe_of_body body
    rw [e]
    exact safe

end RandomFreeB2AAlt
end Masking
