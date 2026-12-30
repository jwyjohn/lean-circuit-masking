/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitPrefix

/-!
# Depth intervals for calls to word circuits

The lower bound concerns an output. The upper bound also covers unused gates.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Cslib.Circuits Rec
open Depth (Env Rows peak)

variable {k N n r a l u d : ℕ} {e : Env k N} {xs : List WireId} {c : Rec.Circuit n k}

private theorem of_list (e : Env k N) (h : xs.length = n) :
    peak (fun i : Fin n => e.v (xs.getD i.val 0)) = e.peak xs := by
  have eq : List.ofFn (fun i : Fin n => e.v (xs.getD i.val 0)) = xs.map e.v := by
    apply List.ext_getElem
    · simp [h]
    intro i hi hj
    have lt : i < xs.length := by simpa using hj
    simp only [List.getElem_ofFn, List.getElem_map, ← List.getElem_eq_getD (h := lt)]
  unfold peak
  rw [eq, List.foldr_map]
  rfl

/-- A circuit maps an input peak to an interval for the output peak. -/
def Cert (c : Rec.Circuit n k) (a l u : ℕ) : Prop :=
  ∀ x : Fin n → ℕ, peak x = a →
    let val := c.wireValue (depthInterpretation (fun _ => 1)) (fun _ => x) (fun _ => 0)
    let p := peak (fun j => val (c.out 0 j))
    (∀ j, val (some (.gate j)) ≤ u) ∧ l ≤ p ∧ p ≤ u

/-- Read off bounds on the library depth including all unused gates. -/
theorem Cert.depth (h : Cert c 0 l u) :
    l ≤ c.depth (fun _ => 1) ∧ c.depth (fun _ => 1) ≤ u := by
  have pi (m : ℕ) : peak (fun _ : Fin m => 0) = 0 := by
    unfold peak
    induction m with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ, List.foldr_cons, ih]; rfl
  obtain ⟨hi, he,_⟩ := h _ (pi n)
  have inp : c.inputVec (fun _ _ => (0 : ℕ)) (fun _ => 0) = fun _ => 0 := by
    ext i; unfold MaskedCircuit.inputVec; split <;> rfl
  unfold MaskedCircuit.wireValue at hi he
  simp only [inp] at hi he
  refine ⟨he.trans ?_,Finset.sup_le (f := gateDepths c.program (fun _ => 1)) (s := Finset.univ)
      fun j _ => hi j⟩
  unfold peak
  change List.foldr (· ⊔ ·) (⊥ : ℕ) _ ≤ weightedDepth c.program (fun _ => 1)
  rw [List.foldr_sup_eq_sup_toFinset]
  apply Finset.sup_le
  intro m hm
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm)
  cases c.out 0 j with
  | none => exact Nat.zero_le _
  | some w =>
    cases w with
    | input i => exact Nat.zero_le _
    | gate i => exact Finset.le_sup (f := gateDepths c.program (fun _ => 1)) (Finset.mem_univ i)

/-- The result of a single output builder. -/
def Result (e : Env k N) (n l u : ℕ) (ys : List (List WireId)) : Prop :=
  ∃ ws, ys = [ws] ∧ Range e n l u ws

/-- Transfer an accepted builder check to the circuit. -/
theorem certify {f : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
    (ok : MaskedCircuit.buildOk 1 n n 1 r f = true)
    (check : ∀ e : Env k (1 * n + r), e.base = randId 1 n 0 → Rows e n a (shareIds n 0) →
      Check e u f (Result e n l u)) :
    Cert (MaskedCircuit.build 1 n n 1 r f) a l u := by
  intro x hx
  let c := MaskedCircuit.build 1 n n 1 r f
  let v := c.wireValue (depthInterpretation (fun _ => 1)) (fun _ => x) (fun _ => 0)
  let t := f.run'.2
  let level := fun i => v (resolve (1 * n + r) t.size i)
  have input (i : ℕ) (hi : i < 1 * n + r) :
      level i = c.inputVec (fun _ => x) (fun _ => 0) ⟨i,hi⟩ := by
    unfold level
    rw [show resolve (1 * n + r) t.size i = some (.input ⟨i,hi⟩) from
      resolve_toId (.input ⟨i,hi⟩)]
    rfl
  have random (i : ℕ) (lo : randId 1 n 0 ≤ i) (hi : i < 1 * n + r) : level i = 0 := by
    change 1 * n ≤ i at lo
    let j : Fin r := ⟨i - 1 * n, (Nat.sub_lt_iff_lt_add' lo).mpr hi⟩
    have hj : randId 1 n j = i := Nat.add_sub_of_le lo
    have eq : stdSrc 1 n r ⟨i,hi⟩ = .inr j := by
      exact (congrArg (stdSrc 1 n r) (Fin.ext hj.symm)).trans
        (stdSrc_randId 1 n r j (hj.trans_lt hi))
    rw [input i hi]
    simp only [MaskedCircuit.inputVec, c, MaskedCircuit.build, eq]
  let e : Env k (1 * n + r) := ⟨level, randId 1 n 0, random⟩
  have len : (shareIds n 0).length = n := by simp [shareIds]
  have ix : (fun i : Fin n => e.v ((shareIds n 0).getD i.val 0)) = x := by
    funext i
    have l : i.val < (shareIds n 0).length := by rw [len]; exact i.isLt
    rw [← List.getElem_eq_getD (h := l)]
    simp only [shareIds, List.getElem_map, List.getElem_range]
    have hi : shareId n 0 i < 1 * n + r := by
      simp only [shareId, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
      exact i.isLt.trans_le (Nat.le_add_right _ _)
    change level _ = _
    rw [input _ hi]
    have eq : stdSrc 1 n r ⟨shareId n 0 i,hi⟩ = .inl (0,i) := stdSrc_shareId 1 n r 0 i hi
    simp only [MaskedCircuit.inputVec, c, MaskedCircuit.build, eq]
  have h0 : Rows e n a (shareIds n 0) := ⟨len, by rw [← of_list e len, ix, hx]⟩
  simp only [MaskedCircuit.buildOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have good : Good e t := by
    refine ⟨ok.1.1.1, ?_, fun w => ?_⟩
    · change randId 1 n 0 + f.run'.2.nextRand ≤ _
      rw [ok.1.1.2]; simp [randId]
    have eq : (fun i : Fin (1 * n + r) => e.v i.val) = c.inputVec (fun _ => x) (fun _ => 0) :=
      funext fun i => input _ i.isLt
    rw [eq]
    change v (resolve (1 * n + r) t.size (Wire.toId w)) = _
    rw [resolve_toId]
    rfl
  obtain ⟨_,_,hi,ws,hw,b,hs,lb,ub⟩ := check e rfl h0 (BuildState.empty _ _) good
  refine ⟨fun j => ?_, ?_⟩
  · have hh := hi (1 * n + r + j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)
    change level (1 * n + r + j.val) ≤ u at hh
    unfold level at hh
    rw [show resolve (1 * n + r) t.size (1 * n + r + j.val) = some (.gate j) from
      resolve_toId (.gate j)] at hh
    exact hh
  · have hw' : f.run'.1 = [ws] := hw
    have eq : (fun i => v (c.out 0 i)) = fun i : Fin n => e.v (ws.getD i.val 0) := by
      funext i
      have l : i.val < ws.length := by rw [hs.len]; exact i.isLt
      rw [← List.getElem_eq_getD (h := l)]
      have out : c.out 0 i = resolve (1 * n + r) t.size ws[i.val] := by
        simp [c, MaskedCircuit.build, hw', l, t]
      rw [out]
    change l ≤ peak (fun i => v (c.out 0 i)) ∧ peak (fun i => v (c.out 0 i)) ≤ u
    rw [eq, of_list e hs.len, hs.eq]
    exact ⟨lb,ub⟩

private theorem before (s : Word.State k N) (inp : Fin c.inputCount → Wire N s.size)
    (h : Good e ⟨s.size + c.size, appendProgram s.program inp c.program,
      s.ok, s.nextRand + c.randCount⟩) : Good e s := by
  refine ⟨h.ok, (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans h.room, fun w => ?_⟩
  rw [show Wire.toId w = Wire.toId (oldWire c.size w) by cases w <;> rfl]
  exact (h.trace _).trans (appendProgram_trace_old _ _ _ _ _ _)

/-- Restrict through an embedded circuit call. -/
instance (base : ℕ) (c : Rec.Circuit n k) (xs : List WireId) :
    Back (call (N := N) base c xs) := by
  constructor
  intro e s h
  unfold call at h
  split at h
  · exact before (c := c) s _ h
  exact Bool.false_ne_true h.ok |>.elim

/-- Use an interval for a child inside any accepted parent. -/
theorem Cert.call (h : Cert c a l u) (hx : Rows e n a xs) (hd : u ≤ d) :
    Check e d (Rec.call e.base c xs) (Range e n l u) := by
  refine Check.raise ?_ hd
  intro s hg
  have hs := Back.old (f := Rec.call e.base c xs) e s hg
  unfold Rec.call at hg ⊢
  split at hg
  case isFalse => exact Bool.false_ne_true hg.ok |>.elim
  rename_i valid
  rw [dite_eq_left valid]
  let inp := fun i => (resolve N s.size (source e.base c xs s i)).get (valid.1 i)
  let x := fun i : Fin n => e.v (xs.getD i.val 0)
  let t : Word.State k N :=
    ⟨s.size + c.size, appendProgram s.program inp c.program, s.ok, s.nextRand + c.randCount⟩
  have gt : Good e t := hg
  have iv : (fun i => s.program.trace (depthInterpretation (fun _ => 1)) (fun j => e.v j.val)
      (inp i)) = c.inputVec (fun _ => x) (fun _ => 0) := by
    funext i
    have eq : resolve N s.size (source e.base c xs s i) = some (inp i) :=
      (Option.some_get (valid.1 i)).symm
    rw [← hs.trace, toId_of_resolve eq]
    unfold source MaskedCircuit.inputVec
    cases c.src i with
    | inl p => rfl
    | inr j =>
      exact e.rand (e.base + s.nextRand + j.val) (by omega)
        ((Nat.add_lt_add_left j.isLt _).trans_le valid.2.2.2)
  have ev (w : Wire c.inputCount c.size) :
      e.v (Wire.toId (appWire inp w)) =
        c.wireValue (depthInterpretation (fun _ => 1)) (fun _ => x) (fun _ => 0) (some w) := by
    rw [gt.trace]
    exact (appendProgram_trace_new _ s.program inp c.program _ w).trans
      (by rw [iv]; rfl)
  obtain ⟨hi, he,hu⟩ := h x ((of_list e hx.len).trans hx.eq)
  let out := fun j => Wire.toId (appWire inp ((c.out 0 j).get (valid.2.1 j)))
  refine ⟨hs, Nat.le_add_right _ _, fun i lo up => ?_, _,⟨List.length_ofFn,rfl⟩,?_⟩
  · change i < N + (s.size + c.size) at up
    let j : Fin c.size := ⟨i - (N + s.size), by omega⟩
    have eq : i = Wire.toId (appWire inp (.gate j)) := by
      change i = N + (s.size + (i - (N + s.size)))
      omega
    rw [eq, ev]
    exact hi j
  · have v : e.peak (List.ofFn out) = peak (fun j =>
        c.wireValue (depthInterpretation (fun _ => 1)) (fun _ => x) (fun _ => 0) (c.out 0 j)) := by
      rw [← of_list e (List.length_ofFn (f := out))]
      apply congrArg peak
      funext j
      have hj : j.val < (List.ofFn out).length := by simp
      rw [← List.getElem_eq_getD (h := hj), List.getElem_ofFn]
      unfold out
      rw [ev, Option.some_get]
    exact ⟨he.trans_eq v.symm,v.le.trans hu⟩

end Masking.PINIConv.UnitDepth
