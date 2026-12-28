/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.GoubinWires
import Mathlib.Tactic.FinCases

/-!
# The exact failure function of Goubin's Boolean to arithmetic conversion

The circuit `goubinB2A k` has ten wires. This file gives its failure function for each word size
`k ≥ 3`. The function does not depend on `k`. The table of the wires is in
`Masking.RandomProbing.GoubinWires`.

## The method

* A set of wires is not a failure set if the values are a function of a pair that is uniform for
  each secret. Twelve sets have this property for each `k` (`Masking.GoubinExact.faces`).
* The lower `j` bits of each wire value depend only on the lower `j` bits of `a`, `b`, and `γ`.
  Thus a failure set for the word size `j` is a failure set for each larger word size
  (`Masking.GoubinExact.fails_of_le`).
* For three bits, a finite check gives 33 failure sets. Each set of wires is a subset of one of
  the twelve sets, or a superset of one of the 33 failure sets.

The finite checks use `decide +kernel`. The kernel does the evaluation, and there is no
additional axiom.

## Main statements

* `Masking.goubinB2A_isFailureSet_iff`: a set of wires is a failure set exactly if it is not a
  subset of one of the twelve sets.
* `Masking.goubinB2A_failureCoeff_mono`: the coefficients do not decrease with the word size.
* `Masking.goubinB2A_failureCoeff`: the failure coefficients for `k ≥ 3`.
* `Masking.goubinB2A_failureFn`: the failure function for `k ≥ 3`.
-/

@[expose] public section

namespace Masking

open Finset Cslib.Circuits

variable {k : ℕ}

namespace GoubinExact

/-! ### The sets that are not failure sets -/

/-- If the values on `P` are a function of a pair that a bijection makes from the sample, for
each secret, then `P` is not a failure set. -/
private theorem not_fails_of_injective {P : Finset (Fin 10)}
    (E : BitVec k → BitVec k × BitVec k → BitVec k × BitVec k)
    (hE : ∀ s, Function.Injective (E s)) (H : Fin 10 → BitVec k × BitVec k → BitVec k)
    (h : ∀ i ∈ P, ∀ s b γ, val (s ^^^ b) b γ i = H i (E s (b, γ))) : ¬ Fails k P := by
  rintro ⟨s, s', hn⟩
  apply hn
  let e (s : BitVec k) := Equiv.ofBijective (E s) (Finite.injective_iff_bijective.mp (hE s))
  have he (s : BitVec k) : obs P s = (fun q (i : P) => H i.1 q) ∘ e s :=
    funext fun q => funext fun i => h i.1 i.2 s q.1 q.2
  rw [he, he]
  exact (sameDist_comp_equiv (e s) _).trans (sameDist_comp_equiv (e s') _).symm

private theorem xor_cancel {a b c : BitVec k} (h : a ^^^ b = a ^^^ c) : b = c :=
  (BitVec.xor_right_inj a).mp h

private theorem xor_cancel_right {a b c : BitVec k} (h : b ^^^ a = c ^^^ a) : b = c :=
  (BitVec.xor_left_inj a).mp h

/-! The values of the wires. Each value has its own lemma. Thus the kernel does not compare two
tables of values. -/

private theorem val_zero (a b γ : BitVec k) : val a b γ 0 = a := rfl
private theorem val_one (a b γ : BitVec k) : val a b γ 1 = b := rfl
private theorem val_two (a b γ : BitVec k) : val a b γ 2 = γ := rfl
private theorem val_three' (a b γ : BitVec k) : val a b γ 3 = a ^^^ γ := rfl
private theorem val_four' (a b γ : BitVec k) : val a b γ 4 = goubinPhi a γ := rfl
private theorem val_five (a b γ : BitVec k) : val a b γ 5 = goubinPhi a γ ^^^ a := rfl
private theorem val_six (a b γ : BitVec k) : val a b γ 6 = γ ^^^ b := rfl
private theorem val_seven' (a b γ : BitVec k) : val a b γ 7 = a ^^^ (γ ^^^ b) := rfl
private theorem val_eight' (a b γ : BitVec k) : val a b γ 8 = goubinPhi a (γ ^^^ b) := rfl

private theorem val_three (s b γ : BitVec k) :
    val (s ^^^ b) b γ 3 = s ^^^ γ ^^^ b := by
  change s ^^^ b ^^^ γ = s ^^^ γ ^^^ b
  rw [BitVec.xor_assoc, BitVec.xor_comm b, BitVec.xor_assoc]

private theorem val_four (s b γ : BitVec k) :
    val (s ^^^ b) b γ 4 = (s ^^^ (γ ^^^ b)) - γ := by
  change goubinPhi (s ^^^ b) γ = _
  rw [goubinPhi, BitVec.xor_assoc, BitVec.xor_comm b γ]

private theorem val_seven (s b γ : BitVec k) : val (s ^^^ b) b γ 7 = s ^^^ γ := by
  change s ^^^ b ^^^ (γ ^^^ b) = s ^^^ γ
  rw [BitVec.xor_comm γ b, BitVec.xor_assoc, ← BitVec.xor_assoc b b γ]
  simp

private theorem val_eight (s b γ : BitVec k) :
    val (s ^^^ b) b γ 8 = (s ^^^ γ) - (γ ^^^ b) := by
  have h := val_seven s b γ
  change s ^^^ b ^^^ (γ ^^^ b) = s ^^^ γ at h
  change goubinPhi (s ^^^ b) (γ ^^^ b) = _
  rw [goubinPhi, h]

private theorem val_nine (s b γ : BitVec k) : val (s ^^^ b) b γ 9 = s - b := by
  have h := goubinB2AFn_eq (s ^^^ b) b γ
  rw [goubinB2AFn] at h
  change goubinPhi (s ^^^ b) (γ ^^^ b) ^^^ (goubinPhi (s ^^^ b) γ ^^^ (s ^^^ b)) = _
  rw [h, BitVec.xor_assoc]
  simp

/-- The twelve maximal sets that are not failure sets, for three or more bits. -/
def faces : List (Finset (Fin 10)) :=
  [{0, 2, 3, 4, 5}, {0, 6, 7, 8}, {1, 2, 6}, {1, 3, 7}, {2, 8}, {2, 9}, {3, 8}, {3, 9}, {4, 6},
    {4, 7}, {6, 9}, {7, 9}]

/-- The pair `(a, γ)` gives these wires. -/
private theorem face_a_γ : ¬ Fails k {0, 2, 3, 4, 5} := by
  refine not_fails_of_injective (fun s q => (s ^^^ q.1, q.2)) ?_
    (fun i q => ![q.1, 0, q.2, q.1 ^^^ q.2, goubinPhi q.1 q.2, goubinPhi q.1 q.2 ^^^ q.1, 0, 0,
      0, 0] i) ?_
  · rintro s ⟨b, γ⟩ ⟨b', γ'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (xor_cancel h₁) h₂
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ _ => val_zero .., fun _ _ _ => val_two .., fun _ _ _ => val_three' ..,
      fun _ _ _ => val_four' .., fun _ _ _ => val_five ..⟩

/-- The pair `(a, γ ⊕ b)` gives these wires. -/
private theorem face_a_mask : ¬ Fails k {0, 6, 7, 8} := by
  refine not_fails_of_injective (fun s q => (s ^^^ q.1, q.2 ^^^ q.1)) ?_
    (fun i q => ![q.1, 0, 0, 0, 0, 0, q.2, q.1 ^^^ q.2, goubinPhi q.1 q.2, 0] i) ?_
  · rintro s ⟨b, γ⟩ ⟨b', γ'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := xor_cancel h₁
    exact Prod.ext rfl (xor_cancel_right h₂)
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ _ => val_zero .., fun _ _ _ => val_six .., fun _ _ _ => val_seven' ..,
      fun _ _ _ => val_eight' ..⟩

/-- The pair `(b, γ)` gives these wires. -/
private theorem face_b_γ : ¬ Fails k {1, 2, 6} := by
  refine not_fails_of_injective (fun _ q => q) (fun _ _ _ h => h)
    (fun i q => ![0, q.1, q.2, 0, 0, 0, q.2 ^^^ q.1, 0, 0, 0] i) ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun _ _ _ => val_one .., fun _ _ _ => val_two .., fun _ _ _ => val_six ..⟩

/-- The pair `(b, s ⊕ γ)` gives these wires. -/
private theorem face_b_sγ : ¬ Fails k {1, 3, 7} := by
  refine not_fails_of_injective (fun s q => (q.1, s ^^^ q.2)) ?_
    (fun i q => ![0, q.1, 0, q.2 ^^^ q.1, 0, 0, 0, q.2, 0, 0] i) ?_
  · rintro s ⟨b, γ⟩ ⟨b', γ'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (xor_cancel h₂)
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ _ => val_one .., val_three, val_seven⟩

/-- Two wires are not a failure set if their values are a bijection of the sample. -/
private theorem not_fails_pair {i j : Fin 10} (hij : i ≠ j)
    (u v : BitVec k → BitVec k × BitVec k → BitVec k)
    (hi : ∀ s b γ, val (s ^^^ b) b γ i = u s (b, γ))
    (hj : ∀ s b γ, val (s ^^^ b) b γ j = v s (b, γ))
    (h : ∀ s b γ b' γ', u s (b, γ) = u s (b', γ') → v s (b, γ) = v s (b', γ') →
      b = b' ∧ γ = γ') : ¬ Fails k {i, j} := by
  refine not_fails_of_injective (fun s q => (u s q, v s q)) ?_
    (fun l q => if l = i then q.1 else q.2) ?_
  · rintro s ⟨b, γ⟩ ⟨b', γ'⟩ e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := h s b γ b' γ' h₁ h₂
    rfl
  · intro l hl s b γ
    rcases mem_insert.mp hl with rfl | hl
    · rw [ite_eq_left rfl, hi]
    · obtain rfl := mem_singleton.mp hl
      rw [ite_eq_right hij.symm, hj]

/-- For each word size, the twelve sets are not failure sets. -/
theorem not_fails_faces : ∀ P ∈ faces, ¬ Fails k P := by
  simp only [faces, List.forall_mem_cons]
  refine ⟨face_a_γ, face_a_mask, face_b_γ, face_b_sγ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ h => absurd h List.not_mem_nil⟩
  · refine not_fails_pair (by decide) (fun _ q => q.2)
      (fun s q => (s ^^^ q.2) - (q.2 ^^^ q.1)) (fun _ _ _ => rfl) val_eight ?_
    rintro s b γ b' γ' h₁ h₂
    dsimp only at h₁ h₂
    subst h₁
    exact ⟨xor_cancel (sub_right_inj.mp h₂), rfl⟩
  · refine not_fails_pair (by decide) (fun _ q => q.2) (fun s q => s - q.1)
      (fun _ _ _ => rfl) val_nine ?_
    exact fun s b γ b' γ' h₁ h₂ => ⟨sub_right_inj.mp h₂, h₁⟩
  · refine not_fails_pair (by decide) (fun s q => s ^^^ q.2 ^^^ q.1)
      (fun s q => (s ^^^ q.2) - (q.2 ^^^ q.1)) val_three val_eight ?_
    rintro s b γ b' γ' h₁ h₂
    dsimp only at h₁ h₂
    rw [BitVec.xor_assoc, BitVec.xor_assoc] at h₁
    have h₁ := xor_cancel h₁
    rw [h₁] at h₂
    obtain rfl := xor_cancel (sub_left_inj.mp h₂)
    exact ⟨xor_cancel h₁, rfl⟩
  · refine not_fails_pair (by decide) (fun s q => s ^^^ q.2 ^^^ q.1) (fun s q => s - q.1)
      val_three val_nine ?_
    intro s b γ b' γ' h₁ h₂
    obtain rfl := sub_right_inj.mp h₂
    exact ⟨rfl, xor_cancel (xor_cancel_right h₁)⟩
  · refine not_fails_pair (by decide) (fun s q => (s ^^^ (q.2 ^^^ q.1)) - q.2)
      (fun _ q => q.2 ^^^ q.1) val_four (fun _ _ _ => rfl) ?_
    rintro s b γ b' γ' h₁ h₂
    dsimp only at h₁ h₂
    rw [h₂] at h₁
    obtain rfl := sub_right_inj.mp h₁
    exact ⟨xor_cancel h₂, rfl⟩
  · refine not_fails_pair (by decide) (fun s q => (s ^^^ (q.2 ^^^ q.1)) - q.2)
      (fun s q => s ^^^ q.2) val_four val_seven ?_
    rintro s b γ b' γ' h₁ h₂
    obtain rfl := xor_cancel h₂
    exact ⟨xor_cancel (xor_cancel (sub_left_inj.mp h₁)), rfl⟩
  · refine not_fails_pair (by decide) (fun _ q => q.2 ^^^ q.1) (fun s q => s - q.1)
      (fun _ _ _ => rfl) val_nine ?_
    intro s b γ b' γ' h₁ h₂
    obtain rfl := sub_right_inj.mp h₂
    exact ⟨rfl, xor_cancel_right h₁⟩
  · refine not_fails_pair (by decide) (fun s q => s ^^^ q.2) (fun s q => s - q.1)
      val_seven val_nine ?_
    exact fun s b γ b' γ' h₁ h₂ => ⟨sub_right_inj.mp h₂, xor_cancel h₁⟩

/-! ### A smaller word size -/

section Width

variable {j : ℕ}

private theorem setWidth_sub (h : j ≤ k) (x y : BitVec k) :
    (x - y).setWidth j = x.setWidth j - y.setWidth j := by
  have e : (x - y).setWidth j + y.setWidth j = x.setWidth j := by
    rw [← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]
  rw [← e, BitVec.add_sub_cancel]

/-- The lower `j` bits of a wire value are the wire value for the lower `j` bits. -/
theorem setWidth_val (h : j ≤ k) (a b γ : BitVec k) (i : Fin 10) :
    (val a b γ i).setWidth j = val (a.setWidth j) (b.setWidth j) (γ.setWidth j) i := by
  have hphi (x r : BitVec k) :
      (goubinPhi x r).setWidth j = goubinPhi (x.setWidth j) (r.setWidth j) := by
    rw [goubinPhi, setWidth_sub h, BitVec.setWidth_xor, goubinPhi]
  fin_cases i <;> simp [val, hphi, BitVec.setWidth_xor]

/-- The lower `j` bits of a uniform word are uniform. -/
theorem isUniform_setWidth (h : j ≤ k) : IsUniform fun x : BitVec k => x.setWidth j := by
  have lift (d : BitVec j) : (d.setWidth k).setWidth j = d := by
    rw [BitVec.setWidth_setWidth_of_le d h, BitVec.setWidth_eq]
  have shift (v w : BitVec j) : count (fun x : BitVec k => x.setWidth j) v =
      count (fun x : BitVec k => x.setWidth j) w := by
    rw [← count_comp_equiv (Equiv.addRight ((w - v).setWidth k)) (fun x => x.setWidth j) w]
    unfold count
    congr 1
    refine filter_congr fun x _ => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [BitVec.setWidth_add _ _ h, lift]
    constructor
    · rintro rfl
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    · intro e
      have e := congrArg (· - (w - v)) e
      simpa [BitVec.add_sub_cancel] using e
  intro w
  have hs := sum_count fun x : BitVec k => x.setWidth j
  rw [sum_congr rfl fun v _ => shift v w, sum_const, card_univ, smul_eq_mul] at hs
  rw [Nat.mul_comm]
  exact hs

/-- A uniform change of the sample space does not change the distribution. -/
private theorem sameDist_comp_uniform {R R' Ω : Type*} [Fintype R] [Fintype R'] [DecidableEq R']
    [DecidableEq Ω] {u : R → R'} (hu : IsUniform u) (f : R' → Ω) : SameDist (f ∘ u) f := by
  intro w
  rw [count_comp, sum_mul, sum_congr rfl fun v _ => hu v, sum_const, smul_eq_mul]
  rfl

private theorem isUniform_prodMap {R R' : Type*} [Fintype R] [Fintype R'] [DecidableEq R']
    {u : R → R'} (hu : IsUniform u) : IsUniform (Prod.map u u) := by
  rintro ⟨v, w⟩
  have h : count (Prod.map u u) (v, w) = count u v * count u w := by
    unfold count
    rw [← card_product, ← filter_product, univ_product_univ]
    congr 1
  rw [h, Fintype.card_prod, Fintype.card_prod, Nat.mul_mul_mul_comm, hu, hu]

/-- A failure set for the word size `j` is a failure set for each larger word size. -/
theorem fails_of_le (h : j ≤ k) {P : Finset (Fin 10)} (hP : Fails j P) : Fails k P := by
  obtain ⟨s, s', hn⟩ := hP
  refine ⟨s.setWidth k, s'.setWidth k, fun hs => hn ?_⟩
  have e (s : BitVec j) : (fun (y : P → BitVec k) i => (y i).setWidth j) ∘
      obs P (s.setWidth k) = obs P s ∘ Prod.map (·.setWidth j) (·.setWidth j) := by
    funext q i
    simp only [Function.comp_apply, obs, setWidth_val h, BitVec.setWidth_xor, Prod.map_fst,
      Prod.map_snd]
    rw [BitVec.setWidth_setWidth_of_le s h, BitVec.setWidth_eq]
  have hs := hs.comp fun (y : P → BitVec k) i => (y i).setWidth j
  rw [e, e] at hs
  have hu := isUniform_prodMap (isUniform_setWidth (k := k) h)
  exact ((sameDist_comp_uniform hu _).symm.trans hs).trans (sameDist_comp_uniform hu _)

end Width

/-! ### Three bits -/

/-- Failure sets for three bits. Each entry has a list of wires with one value for each wire. The
values occur together for the secret `0`. They do not occur together for the secret `1`. -/
def nonfaces : List (List (Fin 10 × BitVec 3)) :=
  [[(0, 0), (1, 0)], [(0, 1), (9, 7)], [(0, 0), (2, 0), (6, 0)], [(0, 1), (2, 0), (8, 7)],
    [(0, 0), (3, 0), (7, 0)], [(0, 1), (3, 0), (8, 1)], [(0, 1), (4, 1), (6, 1)],
    [(0, 1), (4, 1), (7, 0)], [(1, 0), (4, 0)], [(1, 1), (5, 6)], [(1, 0), (8, 0)],
    [(1, 0), (9, 0)], [(1, 0), (2, 0), (3, 0)], [(1, 0), (6, 0), (7, 0)], [(2, 0), (7, 0)],
    [(2, 0), (3, 1), (8, 7)], [(2, 0), (3, 1), (9, 7)], [(2, 0), (4, 0), (6, 0)],
    [(2, 0), (6, 0), (8, 0)], [(2, 0), (6, 0), (9, 0)], [(3, 0), (6, 0)],
    [(3, 0), (4, 0), (7, 0)], [(3, 0), (7, 0), (8, 0)], [(3, 0), (7, 0), (9, 0)],
    [(4, 1), (8, 7)], [(4, 1), (9, 5)], [(4, 1), (6, 0), (7, 7)], [(5, 2), (6, 2)],
    [(5, 2), (7, 1)], [(5, 2), (8, 3)], [(5, 2), (9, 1)], [(6, 0), (7, 1), (9, 7)],
    [(8, 1), (9, 5)]]

/-- The values of the list `l` occur together for the secret `s`. The function examines the 64
samples `(b, γ)`. -/
def occurs (l : List (Fin 10 × BitVec 3)) (s : BitVec 3) : Bool :=
  (List.finRange 8).any fun b => (List.finRange 8).any fun γ =>
    l.all fun w => (val (s ^^^ .ofFin b) (.ofFin b) (.ofFin γ) w.1).toNat == w.2.toNat

private theorem occurs_iff (l : List (Fin 10 × BitVec 3)) (s : BitVec 3) :
    occurs l s = true ↔ ∃ b γ : BitVec 3, ∀ w ∈ l, val (s ^^^ b) b γ w.1 = w.2 := by
  simp only [occurs, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, beq_iff_eq,
    BitVec.toNat_inj]
  exact ⟨fun ⟨b, γ, h⟩ => ⟨.ofFin b, .ofFin γ, h⟩, fun ⟨b, γ, h⟩ => ⟨b.toFin, γ.toFin, h⟩⟩

private theorem nonfaces_witness :
    (nonfaces.all fun l => occurs l 0 && !occurs l 1) = true := by
  decide +kernel

/-- The listed sets are failure sets for each word size with three or more bits. -/
theorem fails_nonfaces (hk : 3 ≤ k) : ∀ l ∈ nonfaces, Fails k (l.map Prod.fst).toFinset := by
  intro l hl
  have h := List.all_eq_true.mp nonfaces_witness l hl
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, occurs_iff, occurs_iff] at h
  obtain ⟨⟨b, γ, h₀⟩, h₁⟩ := h
  refine fails_of_le hk ⟨0, 1, fun hs => ?_⟩
  have hs := hs.count_eq (obs _ 0 (b, γ))
  have hz : count (obs (l.map Prod.fst).toFinset 1) (obs _ 0 (b, γ)) = 0 := by
    refine (count_eq_zero_iff _ _).mpr fun q hq => h₁ ⟨q.1, q.2, fun w hw => ?_⟩
    have hw' : w.1 ∈ (l.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hw)
    exact (congrFun hq ⟨w.1, hw'⟩).trans (h₀ w hw)
  rw [hz] at hs
  exact (count_eq_zero_iff _ _).mp hs (b, γ) rfl

/-! ### All sets of wires -/

/-- The set with the indicator function `f` contains one of the 33 failure sets, or it is a
subset of one of the twelve sets. -/
def covered (f : Fin 10 → Bool) : Bool :=
  (nonfaces.any fun l => l.all fun w => f w.1) ||
    faces.any fun F => (List.finRange 10).all fun i => !f i || decide (i ∈ F)

private theorem covered_all : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : Bool,
    covered ![b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉] = true := by
  decide +kernel

private theorem face_or_nonface (P : Finset (Fin 10)) :
    (∃ F ∈ faces, P ⊆ F) ∨ ∃ l ∈ nonfaces, (l.map Prod.fst).toFinset ⊆ P := by
  let f (i : Fin 10) : Bool := decide (i ∈ P)
  have hf : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] = f := by
    funext i
    fin_cases i <;> rfl
  have h := covered_all (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
  rw [hf, covered, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨l, hl, h⟩ | ⟨F, hF, h⟩
  · refine Or.inr ⟨l, hl, fun i hi => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact of_decide_eq_true (List.all_eq_true.mp h w hw)
  · refine Or.inl ⟨F, hF, fun i hi => ?_⟩
    have h := List.all_eq_true.mp h i (List.mem_finRange i)
    simpa [f, hi] using h

/-- For three or more bits, a set of wires is a failure set exactly if it is not a subset of one
of the twelve sets. -/
theorem fails_iff (hk : 3 ≤ k) (P : Finset (Fin 10)) : Fails k P ↔ ¬ ∃ F ∈ faces, P ⊆ F := by
  constructor
  · rintro h ⟨F, hF, hP⟩
    exact not_fails_faces F hF (h.mono hP)
  · intro h
    obtain ⟨l, hl, hP⟩ := (face_or_nonface P).resolve_left h
    exact (fails_nonfaces hk l hl).mono hP

/-! ### The number of failure sets -/

/-- The complements of the twelve sets. The count with these lists is faster. -/
def cofaces : List (List (Fin 10)) :=
  [[1, 6, 7, 8, 9], [1, 2, 3, 4, 5, 9], [0, 3, 4, 5, 7, 8, 9], [0, 2, 4, 5, 6, 8, 9],
    [0, 1, 3, 4, 5, 6, 7, 9], [0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7, 9],
    [0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 3, 5, 7, 8, 9], [0, 1, 2, 3, 5, 6, 8, 9],
    [0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 4, 5, 6, 8]]

private theorem faces_eq : faces = cofaces.map fun l => l.toFinsetᶜ := by
  decide +kernel

private theorem not_face_iff (P : Finset (Fin 10)) :
    (¬ ∃ F ∈ faces, P ⊆ F) ↔ ∀ l ∈ cofaces, ∃ i ∈ l, i ∈ P := by
  rw [faces_eq]
  simp only [List.mem_map, exists_exists_and_eq_and, not_exists, not_and, subset_iff,
    mem_compl, List.mem_toFinset, not_forall, not_not]
  exact forall₂_congr fun l _ => ⟨fun ⟨i, hi, h⟩ => ⟨i, h, hi⟩, fun ⟨i, h, hi⟩ => ⟨i, hi, h⟩⟩

/-- For three or more bits, a set of wires is a failure set exactly if it has a common element
with each of the twelve complements. -/
theorem fails_iff_cofaces (hk : 3 ≤ k) (P : Finset (Fin 10)) :
    Fails k P ↔ ∀ l ∈ cofaces, ∃ i ∈ l, i ∈ P :=
  (fails_iff hk P).trans (not_face_iff P)

private theorem coeffs_eq : ∀ i ∈ range 11,
    failureCoeff (fun P : Finset (Fin 10) => ∀ l ∈ cofaces, ∃ i ∈ l, i ∈ P) univ i =
      [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1].getD i 0 := by
  decide +kernel

end GoubinExact

open GoubinExact

/-! ### The failure function -/

/-- For three or more bits, a set of wires of Goubin's Boolean to arithmetic conversion is a
failure set exactly if it is not a subset of one of twelve sets. -/
theorem goubinB2A_isFailureSet_iff (hk : 3 ≤ k) (P : Finset (Fin 10)) :
    IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) (P.map (wire k)) ↔
      ¬ ∃ F ∈ faces, P ⊆ F :=
  (isFailureSet_map P).trans (fails_iff hk P)

/-- The failure coefficients of Goubin's Boolean to arithmetic conversion do not decrease if the
word size increases. -/
theorem goubinB2A_failureCoeff_mono {j : ℕ} (h : j ≤ k) (i : ℕ) :
    failureCoeff (IsFailureSet ((goubinB2A j).toGadget (wordInterp j)) (xorEncoding 2 j))
        (goubinB2A j).wires i ≤
      failureCoeff (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinB2A k).wires i := by
  rw [← map_wire, ← map_wire, failureCoeff_map, failureCoeff_map]
  exact card_le_card <| monotone_filter_right _ fun P _ hP =>
    (isFailureSet_map P).mpr (fails_of_le h ((isFailureSet_map P).mp hP))

/-- The failure coefficients of Goubin's Boolean to arithmetic conversion are the same for each
word size `k ≥ 3`. -/
theorem goubinB2A_failureCoeff (hk : 3 ≤ k) (i : ℕ) :
    failureCoeff (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinB2A k).wires i = [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1].getD i 0 := by
  rw [← map_wire, failureCoeff_map, failureCoeff_congr fun P _ =>
    (isFailureSet_map P).trans (fails_iff_cofaces hk P)]
  by_cases hi : i < 11
  · exact coeffs_eq i (mem_range.mpr hi)
  · rw [failureCoeff_eq_zero_of_card_lt _ _ (by simp; omega)]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    rfl

/-- **The failure function of Goubin's Boolean to arithmetic conversion**, for each word size
`k ≥ 3` and for the ten wires of the circuit. -/
theorem goubinB2A_failureFn {K : Type*} [CommRing K] (hk : 3 ≤ k) (p : K) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinB2A k).wires p =
      15 * p ^ 2 * (1 - p) ^ 8 + 104 * p ^ 3 * (1 - p) ^ 7 + 204 * p ^ 4 * (1 - p) ^ 6 +
        251 * p ^ 5 * (1 - p) ^ 5 + 210 * p ^ 6 * (1 - p) ^ 4 + 120 * p ^ 7 * (1 - p) ^ 3 +
        45 * p ^ 8 * (1 - p) ^ 2 + 10 * p ^ 9 * (1 - p) + p ^ 10 := by
  unfold failureFn
  rw [goubinB2A_card_wires]
  simp only [goubinB2A_failureCoeff hk, sum_range_succ, range_zero, sum_empty]
  simp

end Masking
