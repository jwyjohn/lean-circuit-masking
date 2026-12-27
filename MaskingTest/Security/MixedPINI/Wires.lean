/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Fast and exact checks for the order one

The decision procedures of `Masking.IsPINI` and `Masking.IsSNI` examine all sets of wires, and for
each set all pairs of inputs. The functions of this file are for gadgets with one input and one output.
They are faster for two reasons:

* They enumerate the individual wires and the output indices, not the sets of wires. For one wire they
  can try more than one set of shares. A circuit with 18 wires has 262144 sets of wires.
* They compare each input `x` with one other input only: the input that has the value `default` in
  the place of each share that is not in `S` (`simulatable_iff_hide`).

The theorems `pini1_iff` and `sni1_iff` show that the result is the same.
-/

namespace MaskingTest

open Masking

variable {κ V R W Ω : Type} [Fintype V] [DecidableEq V] [Fintype R] [Fintype W] [DecidableEq W]

/-- Replace each share that is not in `S` with the default value. -/
def hide [Inhabited V] {n : Nat} (S : Fin 1 → Finset (Fin n)) (x : Fin 1 → Fin n → V) :
    Fin 1 → Fin n → V :=
  fun i j => if j ∈ S i then x i j else default

omit [Fintype V] [DecidableEq V] in
/-- To decide `Simulatable`, compare each input with one other input. -/
theorem simulatable_iff_hide [Inhabited V] [DecidableEq Ω] {n : Nat}
    (obs : (Fin 1 → Fin n → V) → R → Ω) (S : Fin 1 → Finset (Fin n)) :
    Simulatable obs S ↔ ∀ x, SameDist (obs x) (obs (hide S x)) := by
  constructor
  · intro h x
    exact h x _ fun i j hj => (ite_eq_left hj).symm
  · intro h x x' hx v
    have e : hide S x = hide S x' := by
      funext i j
      by_cases hj : j ∈ S i
      · simp only [hide, ite_eq_left hj, hx i j hj]
      · simp only [hide, ite_eq_right hj]
    rw [(h x).count_eq v, e, (h x').count_eq v]

/-- The decision of `IsPINI G 1`. It enumerates the individual wires and the output indices. -/
def pini1 [Inhabited V] {n : Nat} (G : Gadget (Fin 1) (Fin 1) n n V R W) : Bool :=
  decide ((∀ w, ∃ S : Finset (Fin n), S.card ≤ 1 ∧
      ∀ x, SameDist (G.wire w x) (G.wire w (hide (fun _ => S) x))) ∧
    ∀ j, ∀ x, SameDist (G.wire (G.out 0 j) x) (G.wire (G.out 0 j) (hide (fun _ => {j}) x)))

/-- The function `pini1` decides `IsPINI G 1`. -/
theorem pini1_iff [Inhabited V] {n : Nat} (G : Gadget (Fin 1) (Fin 1) n n V R W) :
    pini1 G = true ↔ IsPINI G 1 := by
  simp only [pini1, decide_eq_true_iff, isPINI_one_iff_wire, simulatable_iff_hide]

/-- The decision of `IsSNI G 1`. It enumerates the individual wires and the output indices. -/
def sni1 [Inhabited V] {nI nO : Nat} (G : Gadget (Fin 1) (Fin 1) nI nO V R W) : Bool :=
  decide ((∀ w, ∃ S : Fin 1 → Finset (Fin nI), (∀ i, (S i).card ≤ 1) ∧
      ∀ x, SameDist (G.wire w x) (G.wire w (hide S x))) ∧
    ∀ l j, ∀ x, SameDist (G.wire (G.out l j) x) (G.wire (G.out l j) (hide (fun _ => ∅) x)))

/-- The function `sni1` decides `IsSNI G 1`. -/
theorem sni1_iff [Inhabited V] {nI nO : Nat} (G : Gadget (Fin 1) (Fin 1) nI nO V R W) :
    sni1 G = true ↔ IsSNI G 1 := by
  simp only [sni1, decide_eq_true_iff, isSNI_one_iff_wire, simulatable_iff_hide]

end MaskingTest
