/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# X1. Sample spaces, simulation and probe budgets
-/

namespace MaskingTest.Review.X1

open Masking

/-- An empty space can connect two different point masses. -/
theorem empty_middle :
    SameDist (fun _ : Unit => false) (Fin.elim0 : Fin 0 → Bool) ∧
    SameDist (Fin.elim0 : Fin 0 → Bool) (fun _ : Unit => true) ∧
    ¬ SameDist (fun _ : Unit => false) (fun _ : Unit => true) ∧
    IsUniform (Fin.elim0 : Fin 0 → Bool) := by
  decide

/-- With empty randomness every function satisfies the correctness equation. -/
theorem empty_coins {ι κ V W : Type} {m n : ℕ}
    (G : Gadget ι κ m n V (Fin 0) W) (a : Encoding m V) (b : Encoding n V)
    (f : (ι → V) → κ → V) : Implements G a b f :=
  fun _ r => Fin.elim0 r

/-- An empty randomness type also suffices for simulation from any shares. -/
theorem empty_simulation {ι V Ω : Type} [DecidableEq Ω] {n : ℕ}
    (f : (ι → Fin n → V) → Fin 0 → Ω) (S : ι → Finset (Fin n)) :
    Simulatable f S := by
  intro _ _ _ v
  simp

/-- A decoder with just one reachable secret. -/
private def constantDecoder : Encoding 1 Bool := ⟨fun _ => false⟩

/-- Even full observations satisfy the comparisons when only one secret occurs. -/
theorem missing_secret :
    ¬ constantDecoder.IsSurjective ∧ constantDecoder.IsPrivate 1 ∧
    IsProbingSecure (Gadget.wiring Unit 1 Bool) constantDecoder 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, h⟩ := h true
    cases h
  · decide
  · decide

/-- Each row and each column contains every symbol once. -/
private def latin : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

/-- Decode two shares by table lookup. -/
private def tableEncoding : Encoding 2 (Fin 3) := ⟨fun x => latin (x 0) (x 1)⟩

/-- A nonassociative decoder can give uniform marginals on every nonempty fibre. -/
theorem uniform_table :
    latin (latin 0 0) 1 ≠ latin 0 (latin 0 1) ∧
    ∀ s, Fintype.card (tableEncoding.Sharing s) = 3 ∧
      ∀ j : Fin 2, IsUniform (fun x : tableEncoding.Sharing s => x.1 j) := by
  decide

/-- The empty tuple decodes to zero for both word encodings. -/
theorem zero_shares (k : ℕ) (x : Fin 0 → BitVec k) :
    (xorEncoding 0 k).decode x = 0 ∧ (addEncoding 0 (BitVec k)).decode x = 0 := by
  simp [xorEncoding, addEncoding]

/-- A simulator from no shares needs an output even when there is no full input. -/
theorem empty_values :
    Simulatable (fun (x : Unit → Fin 1 → Empty) (_ : Unit) => x () 0) (fun _ => ∅) ∧
    ¬ ∃ sim : (Unit → (∅ : Finset (Fin 1)) → Empty) → Unit → Empty,
      ∀ x : Unit → Fin 1 → Empty,
        SameDist (fun _ : Unit => x () 0) (sim fun i j => x i j.1) := by
  constructor
  · exact fun x => (x () 0).elim
  · rintro ⟨sim, _⟩
    exact (sim (fun _ j => (Finset.notMem_empty _ j.property).elim) ()).elim

/-- Independent choice of coordinates lets two sufficient sets be intersected. -/
theorem simulation_inter {ι V R Ω : Type} [Fintype R] [DecidableEq Ω] {n : ℕ}
    {f : (ι → Fin n → V) → R → Ω} {S T : ι → Finset (Fin n)}
    (hs : Simulatable f S) (ht : Simulatable f T) :
    Simulatable f (fun i => S i ∩ T i) := by
  intro x y h
  let z := fun i j => if j ∈ S i then x i j else y i j
  have sx : AgreeOn S x z := fun i j hj => (ite_eq_left hj).symm
  have ty : AgreeOn T z y := by
    intro i j hj
    by_cases hj' : j ∈ S i
    · exact (ite_eq_left hj').trans (h i j (Finset.mem_inter.mpr ⟨hj', hj⟩))
    · exact ite_eq_right hj'
  exact fun v => (hs x z sx v).trans (ht z y ty v)

section Tight

variable {ι κ V R W : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Nonempty R]
  [DecidableEq V] [Nontrivial V] [DecidableEq W] {m n : ℕ}
  {G : Gadget ι κ m n V R W}

omit [Fintype ι] [DecidableEq W] in
private theorem observed_share {P : Finset W} {S : ι → Finset (Fin m)}
    (h : Simulatable (G.obs P) S) {i : ι} {j : Fin m} {w : W} (hw : w ∈ P)
    (he : ∀ x r, G.wire w x r = x i j) : j ∈ S i := by
  by_contra hj
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let x := fun (_ : ι) (_ : Fin m) => a
  let y := fun l k => if l = i ∧ k = j then b else a
  have hag : AgreeOn S x y := by
    intro l k hk
    refine (ite_eq_right ?_).symm
    rintro ⟨rfl, rfl⟩
    exact hj hk
  obtain ⟨e, heq⟩ := (h x y hag).exists_equiv
  obtain ⟨r⟩ := ‹Nonempty R›
  have hv := congrFun (heq r) ⟨w, hw⟩
  simp [Gadget.obs, he, x, y] at hv
  exact hab hv.symm

/-- Probe access to each share tightens the per-input budget below the share count. -/
theorem tight_iff_fixed (access : ∀ i j, ∃ w, ∀ x r, G.wire w x r = x i j)
    (t : ℕ) (ht : t < m) :
    IsNI G t ↔ ∀ P : Finset W, P.card ≤ t →
      ∃ S : ι → Finset (Fin m), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S := by
  constructor
  · intro h P hp
    obtain ⟨S, hs, sim⟩ := h P hp
    exact ⟨S, fun i => (hs i).trans hp, sim⟩
  induction t with
  | zero => exact fun _ => isNI_zero G
  | succ t ih =>
    intro h
    have lower (P : Finset W) (hp : P.card ≤ t) :
        ∃ S : ι → Finset (Fin m), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S := by
      obtain ⟨S, hs, sim⟩ := h P (hp.trans (Nat.le_succ t))
      suffices ∀ I : Finset ι, ∃ U : ι → Finset (Fin m),
          (∀ i ∈ I, (U i).card ≤ t) ∧ Simulatable (G.obs P) U by
        simpa using this Finset.univ
      intro I
      induction I using Finset.induction_on with
      | empty => exact ⟨S, by simp, sim⟩
      | @insert i I _ prev =>
        obtain ⟨U, hu, su⟩ := prev
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (S i).card < (Finset.univ : Finset (Fin m)).card by
            simpa using (hs i).trans_lt ht)
        obtain ⟨w, hw⟩ := access i j
        obtain ⟨T, hT, st⟩ := h (insert w P)
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hp))
        have hjT := observed_share st (Finset.mem_insert_self w P) hw
        have sp := st.restrict_obs (Finset.subset_insert w P)
        refine ⟨_, ?_, simulation_inter su (simulation_inter sim sp)⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · have hsub : U l ∩ (S l ∩ T l) ⊆ (T l).erase j := by
            intro a ha
            obtain ⟨_, ha'⟩ := Finset.mem_inter.mp ha
            obtain ⟨haS, haT⟩ := Finset.mem_inter.mp ha'
            exact Finset.mem_erase.mpr ⟨fun e => hj (e ▸ haS), haT⟩
          apply (Finset.card_le_card hsub).trans
          rw [Finset.card_erase_of_mem hjT]
          exact Nat.sub_le_iff_le_add.mpr (hT l)
        · exact (Finset.card_le_card Finset.inter_subset_left).trans (hu l hl)
    intro P hp
    rcases Nat.eq_or_lt_of_le hp with he | hl
    · simpa only [he] using h P hp
    · exact ih (by omega) lower P (Nat.le_of_lt_succ hl)

end Tight

/-- A probe set of size at least the input width can always use all input shares. -/
theorem ni_all_orders {ι κ V R W : Type} [Fintype R] [DecidableEq V] {m n : ℕ}
    {G : Gadget ι κ m n V R W} (h : IsNI G (m - 1)) (t : ℕ) : IsNI G t := by
  intro P _
  by_cases hp : P.card ≤ m - 1
  · exact h P hp
  · refine ⟨fun _ => Finset.univ, ?_, simulatable_univ _⟩
    simp
    omega

/-- At total budget at least the share count, the extra indices can fill the complement. -/
theorem pini_all_orders {ι κ V R W : Type} [Fintype κ] [Fintype R]
    [DecidableEq V] [DecidableEq W] {n : ℕ} {G : Gadget ι κ n n V R W}
    (h : IsPINI G (n - 1)) (t : ℕ) : IsPINI G t := by
  intro P A _
  by_cases hp : P.card + A.card ≤ n - 1
  · exact h P A hp
  · refine ⟨Aᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
    · simpa using simulatable_univ (G.obs (P ∪ G.outWiresAt A))

/-- Two output positions can select one wire. The same wire supplies both observations. -/
theorem duplicated_output :
    let G := (Gadget.wiring Unit 2 Bool).comapOutputs (fun _ : Bool => ())
    (G.outWiresAt {0}).card = 1 ∧ (G.outWiresAt Finset.univ).card = 2 := by
  decide

end MaskingTest.Review.X1
