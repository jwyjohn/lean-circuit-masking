/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Uniform projections of an SNI output

These proofs use counts on a common sample space. The sample space can be empty.
-/

namespace MaskingTest.Review.X2

open Masking

variable {n k m : ℕ} {ι R W : Type} [Fintype R] [DecidableEq W]

private theorem complete_xor (T : Finset (Fin n)) (hT : T.card = n - 1)
    {x y : Fin n → BitVec k} (h : xorSum x = xorSum y)
    (he : ∀ j ∈ T, x j = y j) : x = y := by
  funext i
  by_cases hi : i ∈ T
  · exact he i hi
  have ht : T = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le
      (fun j hj => Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hj), Finset.mem_univ j⟩)
      (by simp [Finset.card_erase_of_mem, hT])
  have e : (fun j => x j ^^^ y j) = fun j => if j = i then x i ^^^ y i else 0 := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, he j (by simp [ht, hj])]
  have p := congrArg xorSum e
  rw [xorSum_xor, h, BitVec.xor_self, ISW.xorSum_single] at p
  exact BitVec.xor_eq_zero_iff.mp p.symm

/-- A function invariant under a change of any single coordinate is constant. -/
theorem constant_of_coordinate {α β : Type} (f : (Fin n → α) → β)
    (step : ∀ x y i, (∀ j, j ≠ i → x j = y j) → f x = f y)
    (x y : Fin n → α) : f x = f y := by
  let patch (U : Finset (Fin n)) (j : Fin n) := if j ∈ U then y j else x j
  have h (U : Finset (Fin n)) : f x = f (patch U) := by
    induction U using Finset.induction_on with
    | empty => simp [patch]
    | @insert i U _ ih =>
      exact ih.trans (step _ _ i (by intro j hj; simp [patch, hj]))
  simpa [patch] using h Finset.univ

/-- If each possible XOR sum occurs as a fixed output total, SNI makes each projection
onto all but one output position uniform. The output wires may have repeated names. -/
theorem uniform_of_sni (G : Gadget ι (Fin 1) m n (BitVec k) R W)
    (secure : IsSNI G (n - 1))
    (hit : ∀ y : Fin n → BitVec k, ∃ a, ∀ r, xorSum (G.output a r 0) = xorSum y)
    (x : ι → Fin m → BitVec k) (T : Finset (Fin n)) (hT : T.card = n - 1) :
    IsUniform (fun r => T.restrict (G.output x r 0)) := by
  choose a ha using hit
  let f (y : Fin n → BitVec k) (r : R) := G.output (a y) r 0
  let diag (y : Fin n → BitVec k) := count (f y) y
  have same (U : Finset (Fin n)) (hu : U.card = n - 1) (b c : ι → Fin m → BitVec k) :
      SameDist (fun r => U.restrict (G.output b r 0)) (fun r => U.restrict (G.output c r 0)) := by
    let O := U.image fun j => ((0 : Fin 1), j)
    have ho : O.card ≤ n - 1 := Finset.card_image_le.trans_eq hu
    have hm (j : U) : G.out 0 j.val ∈ G.outWires O :=
      Finset.mem_image.mpr ⟨(0,j.val), Finset.mem_image_of_mem _ j.property, rfl⟩
    have h := secure.simulatable_outputs O ho
    exact h.comp (fun z (j : U) => z ⟨_, hm j⟩) b c (by simp [AgreeOn])
  have project (U : Finset (Fin n)) (hu : U.card = n - 1) (y : Fin n → BitVec k) :
      count (fun r => U.restrict (G.output x r 0)) (U.restrict y) = diag y := by
    rw [(same U hu x (a y)).count_eq]
    unfold diag f count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro r _
    exact ⟨fun h => complete_xor U hu (ha y r) (fun j hj => congrFun h ⟨j,hj⟩),
      fun h => congrArg U.restrict h⟩
  have eq (y z : Fin n → BitVec k) : diag y = diag z := by
    apply constant_of_coordinate
    intro b c i he
    let U := Finset.univ.erase i
    have hu : U.card = n - 1 := by simp [U, Finset.card_erase_of_mem]
    have e : U.restrict b = U.restrict c :=
      funext fun j => he j.val (Finset.mem_erase.mp j.property).1
    rw [← project U hu b, ← project U hu c, e]
  let obs := fun r => T.restrict (G.output x r 0)
  have hc (v : T → BitVec k) : count obs v = diag 0 := by
    let y (j : Fin n) := if hj : j ∈ T then v ⟨j,hj⟩ else 0
    have hv : T.restrict y = v := funext fun j => by simp [Finset.restrict, y, j.property]
    rw [← hv]
    exact (project T hT y).trans (eq y 0)
  intro v
  change count obs v * _ = _
  have total := sum_count obs
  simp_rw [hc] at total
  rw [hc, Nat.mul_comm]
  simpa using total

/-- A correct XOR refresh meets the hypothesis on the output totals. -/
theorem refresh_uniform (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W)
    (ok : Implements G (xorEncoding n k) (xorEncoding n k) id)
    (secure : IsSNI G (n - 1)) (x : Fin 1 → Fin n → BitVec k)
    (T : Finset (Fin n)) (hT : T.card = n - 1) :
    IsUniform (fun r => T.restrict (G.output x r 0)) :=
  uniform_of_sni G secure (fun y => ⟨fun _ => y, fun r => ok _ r 0⟩) x T hT

/-- Uniformity on a tuple forces divisibility of the sample count. -/
theorem tuple_dvd {V : Type} [Fintype V] [DecidableEq V] [Inhabited V]
    {T : Finset (Fin n)} {f : R → T → V} (h : IsUniform f) :
    Fintype.card V ^ T.card ∣ Fintype.card R := by
  refine ⟨count f (fun _ => default), ?_⟩
  simpa [Fintype.card_fun, Nat.mul_comm] using (h (fun _ => default)).symm

/-- A positive word width gives the lower bound in units of random words. -/
theorem refresh_words (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1))
    (hk : 1 ≤ k)
    (ok : Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k) (xorEncoding (n+1) k) id)
    (secure : IsSNI (c.toGadget (wordInterp k)) n) : n ≤ c.randCount := by
  let T := (Finset.univ : Finset (Fin (n+1))).erase 0
  have ht : T.card = n := by simp [T, Finset.card_erase_of_mem]
  have h := tuple_dvd (refresh_uniform _ ok secure (fun _ _ => 0) T ht)
  rw [ht, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin] at h
  have hb : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  by_contra! hlt
  exact (Nat.pow_lt_pow_right hb hlt).not_ge (Nat.le_of_dvd (by positivity) h)

end MaskingTest.Review.X2
