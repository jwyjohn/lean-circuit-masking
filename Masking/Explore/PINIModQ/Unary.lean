/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Program

/-!
# Unary programs with one initial zero

Both the reduction and the conversion return one Boolean sharing.
The internal probes determine a set of input wires of at most the
same cardinality. Direct probes of input shares are counted separately.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV

variable {k n r g : ℕ}

/-- Execution, cost and simulation data for a unary circuit.
The gate parameter excludes the initial zero. -/
def Certified (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId)))
    (g : ℕ) (F : Words n k → BitVec k → Prop) : Prop :=
  ∃ (u t : Word.State k (1 * n + r)) (ys : List WireId) (d : ℕ),
    Step (BuildState.empty _ _) u 1 0 0 ∧ (∀ x, valAt u x (1 * n + r) = 0) ∧
    body.run' = ([ys], t) ∧ Step u t g r d ∧ Valid t ys ∧ ys.length = n ∧
    (∀ (x : Fin 1 → Words n k) (ρ : Words r k), F (x 0) (total t ys (inputs x ρ))) ∧
    ∀ (P : Finset WireId) (O : Finset (Fin n)),
      (∀ j ∈ P, Region (randId 1 n 0) u t j) → P.card + O.card < n →
      ∃ D : Finset WireId, D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ shareIds n 0) ∧
        Transfer (randId 1 n 0) u t r D (P ∪ pick ys O)

variable {body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
  {F : Words n k → BitVec k → Prop}

/-- The program satisfies the builder checks. -/
theorem Certified.buildOk (h : Certified body g F) :
    MaskedCircuit.buildOk 1 n n 1 r body = true := by
  obtain ⟨_, _, _, _, hu, _, et, ht, hy, ly, _⟩ := h
  have st := hu.trans ht
  exact buildOk_single et st.ok (by simpa [BuildState.empty] using st.rand) hy ly

/-- The circuit counts the initial constant. -/
theorem Certified.size (h : Certified body g F) :
    (MaskedCircuit.build 1 n n 1 r body).size = g + 1 := by
  obtain ⟨_, _, _, _, hu, _, et, ht, _⟩ := h
  simp [MaskedCircuit.build, et, ht.size, hu.size, BuildState.empty, Nat.add_comm]

/-- The output of the circuit satisfies the value predicate for every tape. -/
theorem Certified.value (h : Certified body g F) (x : Fin 1 → Words n k) (ρ : Words r k)
    (i : Fin 1) :
    F (x 0) (xorSum (((MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)).output
      x ρ i)) := by
  obtain ⟨_, _, _, _, _, _, et, _, _, ly, val, _⟩ := h
  unfold xorSum
  rw [output_list et ly x ρ i]
  exact val x ρ

/-- Convert the transfer on program wires into SNI, including all input probes. -/
theorem Certified.isSNI (h : Certified body g F) :
    IsSNI ((MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · subst n
    exact isSNI_zero _
  obtain ⟨u, t, ys, _, hu, vu, et, ht, _, ly, _, sim⟩ := h
  intro P O hP
  obtain ⟨raw, Q, hc, hQ, obs⟩ := secure_top body u t ys et ly hu.size hu.rand vu ht P
  have cO : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
  obtain ⟨D, cD, hD, tr⟩ := sim Q (O.image Prod.snd) hQ (by omega)
  refine ⟨fun i => CGV.sharesIn n i (raw ∪ D), fun i => ?_, fun x y hxy => ?_⟩
  · exact (card_sharesIn n i _).trans ((Finset.card_union_le _ _).trans (by omega))
  have share (i : Fin 1) (j : Fin n) (hj : shareId n i j ∈ raw ∪ D) :
      x i j = y i j := hxy i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine obs O D tr x y (fun i j hj => share i j (Finset.mem_union_left _ hj)) fun j hj => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hj)
  let a : Fin n := ⟨l, List.mem_range.mp hl⟩
  exact (valAt_share u x _ 0 a).trans ((share 0 a (Finset.mem_union_right _ hj)).trans
    (valAt_share u y _ 0 a).symm)

end Masking.PINIModQ
