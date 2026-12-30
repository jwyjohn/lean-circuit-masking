/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.StrongLimit

/-!
# Cross terms of an embedded ISW product

An off-diagonal pair emits both ordered products. The row folds
preserve each gate of the pair table.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ CGV Coron

variable {k N n base : ℕ} {α β : Type} {s t : Word.State k N} {xs ys : List WireId}

private class Keeps (f : BuildM (wordSignature k) N α) : Prop where
  size : ∀ s, s.size ≤ (f s).2.size
  old : ∀ s x w, w < N + s.size → valAt (f s).2 x w = valAt s x w

private instance (x : α) : Keeps (pure x : BuildM (wordSignature k) N α) :=
  ⟨fun _ => le_rfl, fun _ _ _ _ => rfl⟩

private instance {f : BuildM (wordSignature k) N α} {g : α → BuildM (wordSignature k) N β}
    [Keeps f] [∀ x, Keeps (g x)] : Keeps (f >>= g) :=
  ⟨fun s => (Keeps.size (f := f) s).trans (Keeps.size (f := g (f s).1) _),
    fun s x w hw => (Keeps.old (f := g (f s).1) (f s).2 x w
      (hw.trans_le (Nat.add_le_add_left (Keeps.size (f := f) s) _))).trans
        (Keeps.old (f := f) s x w hw)⟩

private instance (g : α → BuildM (wordSignature k) N β) [∀ x, Keeps (g x)] (l : List α) :
    Keeps (l.mapM g) := by
  induction l with
  | nil => rw [List.mapM_nil]; infer_instance
  | cons a l ih => rw [List.mapM_cons]; infer_instance

private instance (g : β → α → BuildM (wordSignature k) N β) [∀ x y, Keeps (g x y)] (l : List α)
    (x : β) : Keeps (l.foldlM g x) := by
  induction l generalizing x with
  | nil => rw [List.foldlM_nil]; infer_instance
  | cons a l ih => rw [List.foldlM_cons]; infer_instance

private instance (l : List WireId) (i : ℕ) :
    Keeps (getWire (σ := wordSignature k) (inputCount := N) l i) := by
  constructor <;> intros <;> unfold getWire <;> split <;> rfl

private instance (op : WordOp k) (l : List WireId) :
    Keeps (emitL (σ := wordSignature k) (inputCount := N) op l) := by
  constructor
  · intro s
    unfold emitL
    split
    · apply emit_size_ge
    · exact le_rfl
  intro s x w hw
  unfold emitL
  split
  · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr hw)
    obtain ⟨u,hu,he⟩ := emit_trace_old (wordInterp k) op (fun i => l.getD i.val 0) s x w v hv
    simp only [valAt,hu,hv,Option.elim_some,he]
  · rfl

private instance (x y : WireId) : Keeps (Word.and (k := k) (inputCount := N) x y) := by
  unfold Word.and
  infer_instance

private instance (x y : WireId) : Keeps (Word.xor (k := k) (inputCount := N) x y) := by
  unfold Word.xor
  infer_instance

private theorem pair_terms (ha : Valid s xs) (hb : Valid s ys) (la : xs.length = n)
    (lb : ys.length = n) (ps : List (ℕ × ℕ)) (hp : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n)
    (hd : ps.Nodup) (hr : base + s.nextRand + ps.length ≤ N) (i j : Fin n)
    (hij : (i.val,j.val) ∈ ps ∨ (j.val,i.val) ∈ ps) :
    let u := (iswPairsM base xs ys ps s).2
    ∃ w, w < N + u.size ∧ ∀ x, valAt u x w = BCZ.read s xs x i &&& BCZ.read s ys x j := by
  induction ps generalizing s with
  | nil => simp at hij
  | cons p ps ih =>
    obtain ⟨l,m⟩ := p
    have h : l < m ∧ m < n := hp (l,m) (by simp)
    let a : Fin n := ⟨l,h.1.trans h.2⟩
    let b : Fin n := ⟨m,h.2⟩
    rw [List.length_cons] at hr
    obtain ⟨s₀,e₀,h₀⟩ := run_rand s base
    obtain ⟨s₁,e₁,h₁,v₁⟩ := run_and s₀ (read_valid (h₀.keep ha) la a)
      (read_valid (h₀.keep hb) lb b)
    have k₁ := h₀.trans h₁
    obtain ⟨s₂,e₂,h₂,_⟩ := run_xor s₁
      (k₁.valid (show base + s.nextRand < N + s.size by omega)) h₁.last
    have k₂ := k₁.trans h₂
    obtain ⟨s₃,e₃,h₃,v₃⟩ := run_and s₂ (read_valid (k₂.keep ha) la b)
      (read_valid (k₂.keep hb) lb a)
    obtain ⟨s₄,e₄,h₄,_⟩ := run_xor s₃ (h₃.valid h₂.last) h₃.last
    have k₄ := (k₂.trans h₃).trans h₄
    have sub : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n := fun p h => hp p (List.mem_cons_of_mem _ h)
    have room : base + s₄.nextRand + ps.length ≤ N := by rw [k₄.rand]; omega
    obtain ⟨table,u,eu,hu,_,_⟩ := run_pairs s₄ ps (k₄.keep ha) (k₄.keep hb) la lb sub
      (List.nodup_cons.mp hd).2 room
    have eq : (iswPairsM base xs ys ((l,m)::ps) s).2 = u := by
      have eq' : iswPairsM base xs ys ((l,m)::ps) s =
          (((l,m),base + s.nextRand) :: ((m,l),N + s₃.size) :: table,u) := by
        rw [iswPairsM]
        exact (bind_run (get_wire s xs la a)).trans
          ((bind_run (get_wire s xs la b)).trans ((bind_run (get_wire s ys lb a)).trans
            ((bind_run (get_wire s ys lb b)).trans ((bind_run e₀).trans ((bind_run e₁).trans
              ((bind_run e₂).trans ((bind_run e₃).trans ((bind_run e₄).trans (bind_run eu)))))))))
      exact congrArg Prod.snd eq'
    dsimp only
    rw [eq]
    by_cases ht : (i.val,j.val) ∈ ps ∨ (j.val,i.val) ∈ ps
    · have ht' := ih (k₄.keep ha) (k₄.keep hb) sub (List.nodup_cons.mp hd).2 room ht
      rw [eu] at ht'
      obtain ⟨w,hw,vw⟩ := ht'
      exact ⟨w,hw,fun x => (vw x).trans (by rw [read_keep k₄ ha la, read_keep k₄ hb lb])⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hij
    rcases hij with (⟨h₁',h₂'⟩ | h') | (⟨h₁',h₂'⟩ | h')
    · have hi : i = a := Fin.ext h₁'
      have hj : j = b := Fin.ext h₂'
      have keep := ((h₂.trans h₃).trans h₄).trans hu
      refine ⟨_,keep.valid h₁.last,fun x => ?_⟩
      rw [keep.old _ _ h₁.last,v₁,h₀.old _ _ (read_valid ha la a),
        h₀.old _ _ (read_valid hb lb b),hi,hj]
      rfl
    · exact (ht (.inl h')).elim
    · have hj : j = a := Fin.ext h₁'
      have hi : i = b := Fin.ext h₂'
      have keep := h₄.trans hu
      refine ⟨_,keep.valid h₃.last,fun x => ?_⟩
      rw [keep.old _ _ h₃.last,v₃,k₂.old _ _ (read_valid ha la b),
        k₂.old _ _ (read_valid hb lb a),hi,hj]
      rfl
    · exact (ht (.inr h')).elim

private theorem after {f : BuildM (wordSignature k) N α}
    {g : α → BuildM (wordSignature k) N β} [∀ x, Keeps (g x)] {z : β}
    (e : (f >>= g) s = (z,t)) {w} (hw : w < N + (f s).2.size) :
    w < N + t.size ∧ ∀ x, valAt t x w = valAt (f s).2 x w := by
  have h := congrArg Prod.snd e
  change (g (f s).1 (f s).2).2 = t at h
  subst t
  exact ⟨hw.trans_le (Nat.add_le_add_left (Keeps.size (f := g (f s).1) _) _),
    fun x => Keeps.old (f := g (f s).1) _ x w hw⟩

/-- Both ordered cross terms are wires of every embedded product. -/
theorem cross_wire (ha : Valid s xs) (hb : Valid s ys) (la : xs.length = n)
    (lb : ys.length = n) (hr : base + s.nextRand + n * (n-1) / 2 ≤ N)
    {zs} (e : iswMulM base xs ys s = (zs,t)) (i j : Fin n) (hij : i ≠ j) :
    ∃ w, w < N + t.size ∧ ∀ x, valAt t x w = BCZ.read s xs x i &&& BCZ.read s ys x j := by
  obtain ⟨w,hw,he⟩ := pair_terms (base := base) ha hb la lb (iswPairs n)
    (fun ⟨_,_⟩ h => ISW.mem_pairs.mp h) (pairs_nodup n) (by rwa [pairs_length]) i j
    ((lt_or_gt_of_ne hij).imp (fun h => ISW.mem_pairs.mpr ⟨h,j.isLt⟩)
      (fun h => ISW.mem_pairs.mpr ⟨h,i.isLt⟩))
  rw [iswMulM,la] at e
  obtain ⟨hw',he'⟩ := after e hw
  exact ⟨w,hw',fun x => (he' x).trans (he x)⟩

end Masking.PINIConv.Direct
