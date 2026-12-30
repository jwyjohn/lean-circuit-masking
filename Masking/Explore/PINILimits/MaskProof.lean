/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskTable
import Mathlib.Tactic.FinCases

/-!
# Soundness of the continuation test

The semantic pool contains three-bit functions. Packing preserves every
gate. If a value occurs twice among the final two operands and the other
output, the remaining value must have the low bit of the input secret.
This contradicts the matching property at zero.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

open TwoBits

/-- A wire value on three-bit shares and tape. -/
abbrev Fn := Sample → BitVec 3

/-- The row or the column of the origin contains another zero. -/
def Good (f : Fn) := ∃ u, f (1,0,u) = 0 ∨ f (0,1,u) = 0

/-- XOR, addition or subtraction, respectively. -/
def op (i : Fin 3) (x y : Fn) : Fn :=
  match i.val with
  | 0 => fun s => x s ^^^ y s
  | 1 => fun s => x s + y s
  | _ => fun s => x s - y s

/-- One permitted extension of a pool. -/
def Next (p : List Fn) (z : Fn) : Prop :=
  Good z ∧ ∃ i x y, x ∈ p ∧ y ∈ p ∧ Good x ∧ Good y ∧ z = op i x y

/-- A sequence of permitted extensions. -/
inductive Path : ℕ → List Fn → List Fn → Prop
  | nil (p) : Path 0 p p
  | cons {p q z n} (h : Next p z) (tail : Path n (z :: p) q) : Path (n+1) p q

/-- A correct pair of output values on all three-bit samples. -/
def Pair (d : Bool) (x y : Fn) :=
  ∀ s, join d (x s) (y s) = join (!d) s.1 s.2.1

variable {n : ℕ} {p q : List Fn} {x y z f g : Fn} {d : Bool}

/-- Append one gate in program order. -/
theorem Path.push (h : Path n p q) (hz : Next q z) : Path (n + 1) p (z :: q) := by
  induction h with
  | nil => exact .cons hz (.nil _)
  | cons h _ ih => exact .cons h (ih hz)

private theorem as_step (h : Next p z) : code z ∈ step (p.map code) := by
  obtain ⟨hz,i,x,y,hx,hy,_,_,rfl⟩ := h
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hx,
    List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hy, ?_⟩⟩, possible_of_zero _ hz⟩
  fin_cases i <;> simp [op, code_xor, code_add, code_sub]

private theorem reverse_left (i : Fin 3) (x y : Fn) :
    code x ∈ gate (code (op i x y)) (code y) := by
  fin_cases i
  · have e : x = fun s => op 0 x y s ^^^ y s := by funext s; simp [op, BitVec.xor_assoc]
    exact List.mem_cons.mpr (.inl ((congrArg code e).trans (code_xor _ _)))
  · have e : x = fun s => op 1 x y s - y s := by funext s; simp [op]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons.mpr (.inl ((congrArg code e).trans (code_sub _ _)))))
  · have e : x = fun s => op 2 x y s + y s := by funext s; simp [op]
    exact List.mem_cons_of_mem _
      (List.mem_cons.mpr (.inl ((congrArg code e).trans (code_add _ _))))

private theorem reverse_right (i : Fin 3) (x y : Fn) :
    code y ∈ gate (code (op i x y)) (code x) := by
  fin_cases i
  · have e : op 0 x y = op 0 y x := by funext s; exact BitVec.xor_comm _ _
    change code y ∈ gate (code (op 0 x y)) (code x)
    rw [e]
    exact reverse_left 0 y x
  · have e : op 1 x y = op 1 y x := by funext s; exact add_comm _ _
    change code y ∈ gate (code (op 1 x y)) (code x)
    rw [e]
    exact reverse_left 1 y x
  · have e : y = fun s => x s - op 2 x y s := by funext s; simp [op]
    have he := (congrArg code e).trans (code_sub _ _)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_singleton.mpr he)))

private theorem Pair.swap (h : Pair d x y) : Pair d y x := by
  intro s
  rw [← h s]
  cases d
  · exact add_comm _ _
  · exact BitVec.xor_comm _ _

private theorem Pair.other (h : Pair d x y) : code x = target d (code y) := by
  cases d
  · have e : x = fun s => (s.1 ^^^ s.2.1) - y s := by
      funext s
      exact eq_sub_iff_add_eq.mpr (h s)
    rw [e, code_sub, code_xor]
    rfl
  · have e : x = fun s => (s.1 + s.2.1) ^^^ y s := by
      funext s
      have hs : x s ^^^ y s = s.1 + s.2.1 := h s
      rw [← hs, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [e, code_xor, code_add]
    rfl

private theorem no_repeat (i : Fin 3) (d : Bool) (v : Fin 3) (h : Good g)
    (he : Pair d (op i (if v = 0 then g else f) (if v = 1 then g else f))
      (if v = 2 then g else f)) : False := by
  have bad : ∀ (i v : Fin 3) (d : Bool) (a : BitVec 3),
      let b := if v = 0 then 0 else a
      let c := if v = 1 then 0 else a
      join d (op i (fun _ => b) (fun _ => c) (0,0,0)) (if v = 2 then 0 else a) ≠ 1 :=
    by decide +kernel
  obtain ⟨u, hu⟩ := h
  have aux (s : Sample) (hz : g s = 0) (hs : join (!d) s.1 s.2.1 = 1) : False := by
    have e := (he s).trans hs
    apply bad i v d (f s)
    fin_cases i <;> fin_cases v <;> simpa [op, hz] using e
  rcases hu with h₁ | h₂
  · exact aux _ h₁ (by cases d <;> simp [join])
  · exact aux _ h₂ (by cases d <;> simp [join])

private theorem forbid (ht : check d (p.map code) = true) (hz : Next p z)
    (hg : Good g) (hn : Next (z :: p) f) (he : Pair d f g) (hg' : g ∈ z :: p) : False := by
  have h₁ := List.mem_append_right (p.map code) (as_step hz)
  obtain ⟨hf,i,x,y,hx,hy,hgx,hgy,rfl⟩ := hn
  have back {u} (hu : u ∈ p) (hv : g ∈ p)
      (e : code z ∈ gate (code (op i x y)) (code u)) : False := by
    apply apart_sound ht h₁
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, List.mem_map_of_mem hv, he.other.symm⟩, possible_of_zero _ hf⟩,
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hu, e⟩⟩)
  rcases List.mem_cons.mp hx with rfl | hx'
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact no_repeat i d 2 hg he
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact no_repeat i d 1 hgy he
    · exact back hy hg' (reverse_left _ _ _)
  rcases List.mem_cons.mp hy with rfl | hy
  · rcases List.mem_cons.mp hg' with rfl | hg'
    · exact no_repeat i d 0 hgx he
    · exact back hx' hg' (reverse_right _ _ _)
  have hn' : Next p (op i x y) := ⟨hf, i,x,y,hx',hy,hgx,hgy,rfl⟩
  apply apart_sound ht (List.mem_append_right _ (as_step hn'))
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨code g, ?_, he.other.symm⟩
  rcases List.mem_cons.mp hg' with rfl | hg'
  · exact h₁
  · exact List.mem_append_left _ (List.mem_map_of_mem hg')

private theorem two (ht : check d (p.map code) = true) (hp : Path 2 p q)
    (hf : f ∈ q) (hg : g ∈ q) (sf : Good f) (sg : Good g) (he : Pair d f g) : False := by
  cases hp with
  | cons hz h =>
    cases h with
    | cons hw h =>
      cases h
      rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
      · have neq : ∀ (d : Bool) (u : BitVec 3), join d u u ≠ join (!d) 1 0 := by decide
        exact neq d _ (he (1,0,0))
      · exact forbid ht hz sg hw he hg'
      · exact forbid ht hz sf hw he.swap hf'
      · have aux {z u : Fn} (h : Next p z) (hu : u ∈ z :: p) :
            code u ∈ p.map code ++ step (p.map code) := by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_append_right _ (as_step h)
          · exact List.mem_append_left _ (List.mem_map_of_mem hu)
        exact apart_sound ht (aux hz hf') (List.mem_append_right _
          (List.mem_map.mpr ⟨_,aux hz hg', he.other.symm⟩))

/-- No Path of length n+2 from a checked pool has two Good outputs satisfying Pair. -/
theorem exclude (ht : checkMore d n (p.map code) = true) (hp : Path (n+2) p q)
    (hf : f ∈ q) (hg : g ∈ q) (sf : Good f) (sg : Good g) (he : Pair d f g) : False := by
  induction n generalizing p with
  | zero => exact two ht hp hf hg sf sg he
  | succ n ih =>
    cases hp with
    | cons hz h =>
      rw [checkMore] at ht
      refine ih ?_ h
      exact List.all_eq_true.mp ht _ (List.mem_eraseDups.mpr (as_step hz))

end Masking.PINILimits.Lanes
