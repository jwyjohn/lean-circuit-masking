/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures

/-!
# Execution of word circuit builders

The state stores a program with dependent wire indices. The lemmas below track its
values at fixed natural numbers as the program grows.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace BuildM

variable {σ : Signature.{0}} {N : ℕ} {α β : Type}

theorem bind_apply (f : BuildM σ N α) (g : α → BuildM σ N β) (s : BuildState σ N) :
    (f >>= g) s = g (f s).1 (f s).2 := rfl

theorem pure_apply (a : α) (s : BuildState σ N) :
    (pure a : BuildM σ N α) s = (a, s) := rfl

theorem getWire_eq (s : BuildState σ N) (xs : List WireId) (i : ℕ) (hi : i < xs.length) :
    getWire xs i s = (xs[i], s) := by
  simp [getWire, List.getElem?_eq_getElem hi]

/-- A map that emits one gate per element returns consecutive identifiers. -/
theorem mapM_ids (f : α → BuildM σ N WireId) (xs : List α) (s : BuildState σ N)
    (h : ∀ a ∈ xs, ∀ t, (f a t).1 = N + t.size ∧ (f a t).2.size = t.size + 1) :
    (xs.mapM f s).1 = (List.range xs.length).map (N + s.size + ·) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨he, hs⟩ := h a (by simp) s
    rw [List.mapM_cons, List.length_cons, List.range_succ_eq_map]
    simp only [bind_apply, pure_apply, he, ih _ (fun a ha => h a (by simp [ha])), hs,
      List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, Nat.add_assoc,
      Nat.add_comm 1]

/-- A fold preserves an invariant indexed by the prefix it has processed. -/
theorem foldlM_inv (f : β → α → BuildM σ N β)
    (P : List α → β → BuildState σ N → Prop)
    (xs : List α) (b : β) (s : BuildState σ N) (init : P [] b s)
    (step : ∀ ys a zs y t, xs = ys ++ a :: zs → P ys y t →
      P (ys ++ [a]) (f y a t).1 (f y a t).2) :
    P xs (xs.foldlM f b s).1 (xs.foldlM f b s).2 := by
  suffices ∀ ys zs y t, xs = ys ++ zs → P ys y t →
      P xs (zs.foldlM f y t).1 (zs.foldlM f y t).2 from this [] xs b s rfl init
  intro ys zs
  induction zs generalizing ys with
  | nil =>
    intro y t h hp
    rw [List.append_nil] at h
    subst ys
    exact hp
  | cons a zs ih =>
    intro y t h hp
    rw [List.foldlM_cons, bind_apply]
    exact ih (ys ++ [a]) _ _ (by simp [h]) (step ys a zs y t h hp)

end BuildM

namespace Word

abbrev State (k N : ℕ) := BuildState (wordSignature k) N

variable {k N : ℕ}

/-- The value of a word wire for an input vector. -/
def valAt (s : State k N) (x : Fin N → BitVec k) (a : WireId) : BitVec k :=
  (resolve N s.size a).elim default (s.program.trace (wordInterp k) x)

theorem valAt_input (s : State k N) (x : Fin N → BitVec k) (a : WireId) (ha : a < N) :
    valAt s x a = x ⟨a, ha⟩ := by simp [valAt, resolve, ha]

def Valid (s : State k N) (xs : List WireId) : Prop := ∀ a ∈ xs, a < N + s.size

theorem Valid.get {s : State k N} {xs : List WireId} (h : Valid s xs)
    (i : ℕ) (hi : i < xs.length) : xs[i] < N + s.size := h _ (List.getElem_mem hi)

/-- A successful extension preserves all old wires and records the three costs. -/
structure Step (s t : State k N) (g r d : ℕ) : Prop where
  size : t.size = s.size + g
  rand : t.nextRand = s.nextRand + r
  cost : countOps t.program (fun op => !op.IsXorAffine) =
    countOps s.program (fun op => !op.IsXorAffine) + d
  ok : t.ok = s.ok
  old : ∀ x a, a < N + s.size → valAt t x a = valAt s x a

namespace Step

variable {s t u : State k N} {g r d g' r' d' : ℕ}

theorem refl (s : State k N) : Step s s 0 0 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem valid (h : Step s t g r d) {a : WireId} (ha : a < N + s.size) : a < N + t.size := by
  rw [h.size, ← Nat.add_assoc]
  exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)

theorem keep (h : Step s t g r d) {xs : List WireId} (hx : Valid s xs) : Valid t xs :=
  fun a ha => h.valid (hx a ha)

theorem map (h : Step s t g r d) {xs : List WireId} (hx : Valid s xs) (x : Fin N → BitVec k) :
    xs.map (valAt t x) = xs.map (valAt s x) :=
  List.map_congr_left fun a ha => h.old x a (hx a ha)

theorem trans (h : Step s t g r d) (h' : Step t u g' r' d') :
    Step s u (g + g') (r + r') (d + d') where
  size := by rw [h'.size, h.size, Nat.add_assoc]
  rand := by rw [h'.rand, h.rand, Nat.add_assoc]
  cost := by rw [h'.cost, h.cost, Nat.add_assoc]
  ok := h'.ok.trans h.ok
  old x a ha := (h'.old x a (h.valid ha)).trans (h.old x a ha)

theorem cast (h : Step s t g r d) (hg : g = g') (hr : r = r') (hd : d = d') :
    Step s t g' r' d' := hg ▸ hr ▸ hd ▸ h

end Step

theorem run_rand (s : State k N) (base : ℕ) :
    ∃ t, freshRand base s = (base + s.nextRand, t) ∧ Step s t 0 1 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem run_emit (s : State k N) (op : WordOp k)
    (args : Fin ((wordSignature k).Arity op) → WireId)
    (ha : ∀ i, args i < N + s.size) :
    ∃ t, emit op args s = (N + s.size, t) ∧
      Step s t 1 0 (if !op.IsXorAffine then 1 else 0) ∧
      ∀ x, valAt t x (N + s.size) = wordInterp k op (fun i => valAt s x (args i)) := by
  have hv := fun i => (resolve_isSome_iff _ _ _).2 (ha i)
  let w := fun i => (resolve N s.size (args i)).get (hv i)
  have hw : ∀ i, resolve N s.size (args i) = some (w i) := fun _ => (Option.some_get _).symm
  obtain ⟨hs, ho, he⟩ := emit_size_of_wellFormed op args s ha
  refine ⟨(emit op args s).2, Prod.ext he rfl, ⟨hs, ?_, ?_, ho, ?_⟩, ?_⟩
  · unfold emit
    rw [dite_eq_left hv]
    rfl
  · unfold emit
    rw [dite_eq_left hv]
    exact countOps_gate _ _ _
  · intro x a h
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).2 h)
    obtain ⟨v', hv'', eq⟩ := emit_trace_old (wordInterp k) op args s x a v hv'
    simpa only [valAt, hv'', hv', Option.elim_some] using eq
  · intro x
    obtain ⟨v, hv', eq⟩ := emit_trace_new (wordInterp k) op args s x w hw
    rw [he] at hv'
    simp only [valAt, hv', hw, Option.elim_some, eq]

theorem run_emitL (s : State k N) (op : WordOp k) (args : List WireId)
    (len : args.length = (wordSignature k).Arity op) (ha : Valid s args) :
    ∃ t, emitL op args s = (N + s.size, t) ∧
      Step s t 1 0 (if !op.IsXorAffine then 1 else 0) ∧
      ∀ x, valAt t x (N + s.size) =
        wordInterp k op (fun i => valAt s x (args.getD i.val 0)) := by
  unfold emitL
  rw [ite_eq_left len]
  apply run_emit
  intro i
  have hi : i.val < args.length := len.symm ▸ i.isLt
  rw [← List.getElem_eq_getD (h := hi)]
  exact ha.get _ hi

theorem run_const (s : State k N) (v : BitVec k) :
    ∃ t, const v s = (N + s.size, t) ∧ Step s t 1 0 0 ∧
      ∀ x, valAt t x (N + s.size) = v :=
  run_emitL s (.const v) [] rfl (by simp [Valid])

variable {a b : WireId}

theorem run_xor (s : State k N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ t, xor a b s = (N + s.size, t) ∧ Step s t 1 0 0 ∧
      ∀ x, valAt t x (N + s.size) = valAt s x a ^^^ valAt s x b :=
  run_emitL s .xor [a,b] rfl (by simp [Valid, ha, hb])

theorem run_and (s : State k N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ t, and a b s = (N + s.size, t) ∧ Step s t 1 0 1 ∧
      ∀ x, valAt t x (N + s.size) = valAt s x a &&& valAt s x b :=
  run_emitL s .and [a,b] rfl (by simp [Valid, ha, hb])

theorem run_add (s : State k N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ t, add a b s = (N + s.size, t) ∧ Step s t 1 0 1 ∧
      ∀ x, valAt t x (N + s.size) = valAt s x a + valAt s x b :=
  run_emitL s .add [a,b] rfl (by simp [Valid, ha, hb])

theorem run_sub (s : State k N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ t, sub a b s = (N + s.size, t) ∧ Step s t 1 0 1 ∧
      ∀ x, valAt t x (N + s.size) = valAt s x a - valAt s x b :=
  run_emitL s .sub [a,b] rfl (by simp [Valid, ha, hb])

theorem run_shl (s : State k N) (ha : a < N + s.size) (n : ℕ) :
    ∃ t, shl a n s = (N + s.size, t) ∧ Step s t 1 0 0 ∧
      ∀ x, valAt t x (N + s.size) = valAt s x a <<< n :=
  run_emitL s (.shl n) [a] rfl (by simp [Valid, ha])

theorem Step.last {s t : State k N} {r d : ℕ} (h : Step s t 1 r d) :
    N + s.size < N + t.size := by rw [h.size]; exact Nat.lt_succ_self _

theorem run_psi (s : State k N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ t, psi a b s = (N + s.size + 1, t) ∧ Step s t 2 0 1 ∧
      ∀ x, valAt t x (N + s.size + 1) = (valAt s x a ^^^ valAt s x b) - valAt s x b := by
  obtain ⟨u, eu, hu, vu⟩ := run_xor s ha hb
  obtain ⟨t, et, ht, vt⟩ := run_sub u hu.last (hu.valid hb)
  have e : N + s.size + 1 = N + u.size := by rw [hu.size, Nat.add_assoc]
  refine ⟨t, ?_, hu.trans ht, fun x => ?_⟩
  · simp only [psi, BuildM.bind_apply, eu, et, e]
  · rw [e, vt, vu, hu.old x b hb]

/-- A map of independent calls gives the mapped values and adds their costs. -/
theorem run_mapM {α : Type} (s : State k N) (xs : List α)
    (f : α → BuildM (wordSignature k) N WireId) (g d : ℕ)
    (v : (Fin N → BitVec k) → α → BitVec k)
    (hf : ∀ a ∈ xs, ∀ (u : State k N) i j, Step s u i 0 j →
      ∃ b t, f a u = (b,t) ∧ Step u t g 0 d ∧ b < N + t.size ∧
        ∀ x, valAt t x b = v x a) :
    ∃ ys t, xs.mapM f s = (ys,t) ∧ Step s t (xs.length * g) 0 (xs.length * d) ∧
      Valid t ys ∧ ys.length = xs.length ∧ ∀ x, ys.map (valAt t x) = xs.map (v x) := by
  induction xs generalizing s with
  | nil => exact ⟨[], s, rfl, by simpa using Step.refl s, by simp [Valid], rfl, fun x => rfl⟩
  | cons a xs ih =>
    obtain ⟨b, u, eu, hu, hb, vb⟩ := hf a (by simp) s 0 0 (.refl _)
    obtain ⟨ys, t, et, ht, hy, len, vy⟩ :=
      ih u (fun a ha w i j hw => hf a (by simp [ha]) w _ _ (hu.trans hw))
    refine ⟨b :: ys, t, ?_, ?_, ?_, by simp [len], fun x => ?_⟩
    · simp only [List.mapM_cons, BuildM.bind_apply, eu, et, BuildM.pure_apply]
    · exact (hu.trans ht).cast (by simp [Nat.succ_mul, Nat.add_comm]) rfl
        (by simp [Nat.succ_mul, Nat.add_comm])
    · simp [Valid, ht.valid hb]
      exact hy
    · simp only [List.map_cons, ht.old x b hb, vb, vy]

theorem buildOk_single {m n o r : ℕ}
    {body : BuildM (wordSignature k) (m * n + r) (List (List WireId))}
    {ys : List WireId} {t : State k (m * n + r)} (e : body.run' = ([ys], t))
    (hok : t.ok = true) (hr : t.nextRand = r) (hy : Valid t ys) (hl : ys.length = o) :
    MaskedCircuit.buildOk m n o 1 r body = true := by
  simp [MaskedCircuit.buildOk, e, hok, hr, hl, List.all_eq_true, resolve_isSome_iff]
  exact hy

theorem valid_shares {n r : ℕ} (s : State k (N * n + r)) (i : ℕ) (hi : i < N) :
    Valid s (shareIds n i) := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have e := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul, Nat.mul_comm i] at e
  have h := List.mem_range.mp hj
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (n * i))
    (e.trans ((Nat.le_add_right _ r).trans (Nat.le_add_right _ _)))

section Layout

variable {m n o r : ℕ}

/-- The standard input vector does not depend on the program. -/
def inputs (x : Fin m → Fin n → BitVec k) (ρ : Fin r → BitVec k)
    (i : Fin (m * n + r)) : BitVec k :=
  match stdSrc m n r i with
  | .inl p => x p.1 p.2
  | .inr q => ρ q

theorem valAt_share (s : State k (m * n + r)) (x : Fin m → Fin n → BitVec k)
    (ρ : Fin r → BitVec k) (i : Fin m) (j : Fin n) :
    valAt s (inputs x ρ) (shareId n i j) = x i j := by
  have h : shareId n i j < m * n + r :=
    valid_shares (BuildState.empty (wordSignature k) (m * n + r)) i.val i.isLt
    _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
  rw [valAt_input s _ (shareId n i j) h]
  rw [inputs, stdSrc_shareId m n r i j]

theorem valAt_rand (s : State k (m * n + r)) (x : Fin m → Fin n → BitVec k)
    (ρ : Fin r → BitVec k) (q : Fin r) :
    valAt s (inputs x ρ) (randId m n q) = ρ q := by
  have h : randId m n q < m * n + r := Nat.add_lt_add_left q.isLt (m * n)
  rw [valAt_input s _ (randId m n q) h]
  rw [inputs, stdSrc_randId m n r q]

theorem map_shares (s : State k (m * n + r)) (x : Fin m → Fin n → BitVec k)
    (ρ : Fin r → BitVec k) (i : Fin m) :
    (shareIds n i).map (valAt s (inputs x ρ)) = List.ofFn (x i) := by
  apply List.ext_getElem (by simp [shareIds])
  intro j _ hj
  simp only [List.length_ofFn] at hj
  simp only [shareIds, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact valAt_share s x ρ i ⟨j, hj⟩

theorem wire_val (body : BuildM (wordSignature k) (m * n + r) (List (List WireId)))
    (x : Fin m → Fin n → BitVec k) (ρ : Fin r → BitVec k) (a : WireId) :
    (MaskedCircuit.build m n o 1 r body).wireValue (wordInterp k) x ρ
      (resolve (m * n + r) body.run'.2.size a) = valAt body.run'.2 (inputs x ρ) a := by
  have hx : (MaskedCircuit.build m n o 1 r body).inputVec x ρ = inputs x ρ := by
    funext i
    simp only [MaskedCircuit.inputVec, MaskedCircuit.build, inputs]
    cases stdSrc m n r i <;> rfl
  unfold valAt
  cases resolve (m * n + r) body.run'.2.size a with
  | none => rfl
  | some w =>
    exact congrArg (fun y => body.run'.2.program.trace (wordInterp k) y w) hx

theorem output_list {body : BuildM (wordSignature k) (m * n + r) (List (List WireId))}
    {ys : List WireId} {t : State k (m * n + r)} (e : body.run' = ([ys], t))
    (hl : ys.length = o) (x : Fin m → Fin n → BitVec k) (ρ : Fin r → BitVec k) (j : Fin 1) :
    List.ofFn (((MaskedCircuit.build m n o 1 r body).toGadget (wordInterp k)).output x ρ j) =
      ys.map (valAt t (inputs x ρ)) := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  simp only [List.length_ofFn] at hi
  have hy : i < ys.length := hl.symm ▸ hi
  rw [List.getElem_ofFn, List.getElem_map]
  simp only [Gadget.output, MaskedCircuit.toGadget, MaskedCircuit.build, e, Fin.val_zero,
    List.getElem?_cons_zero, Option.bind_some, List.getElem?_eq_getElem hy]
  exact (wire_val (o := o) body x ρ ys[i]).trans (by rw [e])

end Layout

end Word

end Masking
