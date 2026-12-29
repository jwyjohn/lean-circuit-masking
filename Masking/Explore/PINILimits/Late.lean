/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.TwoBits
public import Masking.Security.MixedPINI.Conversions
import Mathlib.Tactic.FinCases

/-!
# Introducing the second share in the last two gates

The two four-gate circuits at width two compute a wire `w = o (u a r) b`
and return `p (t a r) w` and `v a r`. At width three or more these three
equations preclude a correct 1-PINI conversion with a finite nonempty tape.
The operations are XOR, AND, OR, addition and subtraction in either order.
The functions of the first share and the tape and all other wires are unrestricted.
-/

@[expose] public section

namespace Masking.PINILimits

open TwoBits

variable {k : ℕ}

private abbrev FitsThree (d : Bool) (o p : Bin) (a u v t : BitVec 3) :=
  ∀ b, join d (run p t (run o u b)) v = join (!d) a b

private theorem obstruction :
    ∀ (d : Bool) (o p : Bin) (u t : BitVec 3), FitsThree d o p 0 u 1 t →
      ∀ v' t', ¬ FitsThree d o p 1 u v' t' := by decide +kernel

private theorem join_three (hk : 3 ≤ k) (d : Bool) (x y : BitVec k) :
    (join d x y).setWidth 3 = join d (x.setWidth 3) (y.setWidth 3) := by
  cases d <;> simp [join, BitVec.setWidth_add _ _ hk]

private theorem run_three (hk : 3 ≤ k) (o : Bin) (x y : BitVec k) :
    (run o x y).setWidth 3 = run o (x.setWidth 3) (y.setWidth 3) := by
  have sub (a b : BitVec k) : (a - b).setWidth 3 = a.setWidth 3 - b.setWidth 3 := by
    rw [eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ hk, sub_add_cancel]
  fin_cases o <;> simp [run, sub, BitVec.setWidth_add _ _ hk]

private theorem recover (o : Bin) :
    ∃ b : BitVec k, Function.Injective (fun x => run o x b) := by
  fin_cases o
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨BitVec.allOnes k, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩

private theorem cancel_join (d : Bool) (x y z : BitVec k) (h : join d x y = join d x z) :
    y = z := by
  cases d
  · exact add_left_cancel h
  · exact (BitVec.xor_right_inj x).mp h

variable {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]

/-- At width at least three, correct conversion with a nonempty finite tape and
the stated equations for one wire and the ordered outputs precludes 1-PINI.
Both operations range over `TwoBits.Bin`. -/
theorem not_isPINI_of_late_second (hk : 3 ≤ k)
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) (d : Bool)
    (hc : ∀ x r, join d (G.output x r 0 0) (G.output x r 0 1) = join (!d) (x 0 0) (x 0 1))
    (o p : Bin) (w : W) (u t v : BitVec k → R → BitVec k)
    (hw : ∀ x r, G.wire w x r = run o (u (x 0 0) r) (x 0 1))
    (h₀ : ∀ x r, G.output x r 0 0 = run p (t (x 0 0) r) (G.wire w x r))
    (h₁ : ∀ x r, G.output x r 0 1 = v (x 0 0) r) : ¬ IsPINI G 1 := by
  intro h
  have eq (a b : BitVec k) (r : R) :
      join d (run p (t a r) (run o (u a r) b)) (v a r) = join (!d) a b := by
    have e := hc (fun _ => ![a,b]) r
    rw [h₀, h₁, hw] at e
    exact e
  obtain ⟨hwire,hout⟩ := (isPINI_one_iff_wire _).mp h
  obtain ⟨r₀⟩ := ‹Nonempty R›
  let x (a b : BitVec k) : Fin 1 → Fin 2 → BitVec k := fun _ => ![a,b]
  let b := join d (G.output (x 0 0) r₀ 0 0) 1
  obtain ⟨e, he⟩ := (hout 0 (x 0 0) (x 0 b) (by
    intro _ j hj
    rw [Finset.mem_singleton.mp hj]
    rfl)).exists_equiv
  let r := e r₀
  have ev : v 0 r = 1 := by
    have hc' := hc (x 0 b) r
    rw [h₁, show G.output (x 0 b) r 0 0 = G.output (x 0 0) r₀ 0 0 from he r₀] at hc'
    have eb : join (!d) (0 : BitVec k) b = b := by cases d <;> simp [join]
    exact cancel_join d _ _ _ (hc'.trans eb)
  obtain ⟨z, hz⟩ := recover (k := k) o
  obtain ⟨S,hS,hs⟩ := hwire w
  have eu : ∃ s, u 1 s = u 0 r := by
    by_cases hi : (0 : Fin 2) ∈ S
    · have surj : Function.Surjective (run o (u 1 r)) := by
        apply Finite.surjective_of_injective
        intro y y' hy
        apply cancel_join (!d) 1
        rw [← eq 1 y r, ← eq 1 y' r, hy]
      obtain ⟨y,hy⟩ := surj (run o (u 0 r) z)
      obtain ⟨f,hf⟩ := (hs (x 1 y) (x 1 z) (by
        intro _ j hj
        rw [Finset.card_le_one.mp hS _ hj _ hi]
        rfl)).exists_equiv
      have hf' := hf r
      rw [hw,hw] at hf'
      exact ⟨f r, hz (hf'.trans hy)⟩
    · obtain ⟨f,hf⟩ := (hs (x 0 z) (x 1 z) (by
        intro _ j hj
        fin_cases j
        · exact (hi hj).elim
        · rfl)).exists_equiv
      have hf' := hf r
      rw [hw,hw] at hf'
      exact ⟨f r, hz hf'⟩
  obtain ⟨s, es⟩ := eu
  have fit (a : BitVec k) (q : R) :
      FitsThree d o p (a.setWidth 3) ((u a q).setWidth 3) ((v a q).setWidth 3)
        ((t a q).setWidth 3) := by
    intro y
    have el := congrArg (BitVec.setWidth 3) (eq a (y.setWidth k) q)
    simpa only [join_three hk, run_three hk, BitVec.setWidth_setWidth_of_le _ hk,
      BitVec.setWidth_eq] using el
  have f₀ := fit 0 r
  have f₁ := fit 1 s
  have one : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  rw [ev, one, show (0 : BitVec k).setWidth 3 = 0 from BitVec.setWidth_ofNat_of_le hk 0] at f₀
  rw [es, one] at f₁
  exact obstruction d o p _ _ f₀ _ _ f₁

end Masking.PINILimits
