/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Binary

/-!
# Excluding twelve tapes for B2A

Translate each output separately so that zero occurs and the number of
odd values is a multiple of eight. The sum of all twelve values of this
output is zero modulo eight. Each pair sum has the same property. Its
uniformity within parity classes now forces an odd count of each odd
residue. Thus each output has eight odd values and four zeros. The two
sets of odd residues of any pair must cover all four odd residues.
Three such sets cannot exist.
-/

@[expose] public section

namespace Masking.PINILimits

namespace PairLaw

private abbrev B := BitVec 3

variable {R : Type*} [Fintype R]

private theorem translate (f : R → B) (d v : B) :
    count (fun r => f r - d) v = count f (v + d) := by
  unfold count
  congr 1
  ext r
  simp [sub_eq_iff_eq_add]

private theorem pair_translate {f g : R → B} (a b : B)
    (h : UniformParity fun r => f r + g r) :
    UniformParity fun r => (f r - a) + (g r - b) := by
  have e : (fun r => (f r - a) + (g r - b)) = fun r => f r + g r - (a + b) := by
    funext r
    abel
  intro v w hv
  rw [e, translate, translate]
  exact h _ _ (by simp only [par_add, hv])

private theorem centre (hc : Fintype.card R = 12) (f : R → B) (hm : ∀ v, 4 ∣ count f v) :
    ∃ d, let g := fun r => f r - d
         (∀ v, 4 ∣ count g v) ∧ 0 < count g 0 ∧ 8 ∣ count (par ∘ g) true := by
  have hd (b : Bool) : 4 ∣ count (par ∘ f) b := by
    rw [count_comp]
    exact Finset.dvd_sum fun v _ => hm v
  have hs := sum_count (par ∘ f)
  rw [Fintype.sum_bool, hc] at hs
  obtain ⟨b,hb,ht⟩ : ∃ b : Bool, 0 < count (par ∘ f) b ∧ 8 ∣ count (par ∘ f) (!b) := by
    have := hd true
    have := hd false
    by_cases h : 8 ∣ count (par ∘ f) true
    · exact ⟨false,by omega,h⟩
    · exact ⟨true,by omega,by simp only [Bool.not_true]; omega⟩
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hb
  have he : par (f r) = b := (Finset.mem_filter.mp hr).2
  refine ⟨f r, fun v => ?_, ?_, ?_⟩
  · rw [translate]
    exact hm _
  · exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_self _⟩⟩
  · have eq : count (par ∘ fun s => f s - f r) true = count (par ∘ f) (!b) := by
      unfold count
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, par_sub, he]
      cases b <;> cases par (f s) <;> decide
    exact eq.symm ▸ ht

private theorem total_zero (f : R → B) (hm : ∀ v, 4 ∣ count f v)
    (ho : 8 ∣ count (par ∘ f) true) : ∑ r, f r = 0 := by
  have half : ∀ v : B, 4 • v = 4 • (if par v then (1 : B) else 0) := by decide +kernel
  have he : ∑ r, f r = ∑ r, if par (f r) then (1 : B) else 0 := by
    rw [← Finset.sum_fiberwise' Finset.univ f (fun v => v),
      ← Finset.sum_fiberwise' Finset.univ f (fun v => if par v then (1 : B) else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, Finset.sum_const]
    obtain ⟨n,hn⟩ := hm v
    unfold count at hn
    rw [hn, mul_nsmul, mul_nsmul, half]
  rw [he, ← Finset.sum_filter, Finset.sum_const]
  change count (par ∘ f) true • (1 : B) = 0
  obtain ⟨n,hn⟩ := ho
  rw [hn, mul_nsmul, show 8 • (1 : B) = 0 by decide, smul_zero]

private theorem odd_pair (hc : Fintype.card R = 12) (f : R → B) (hu : UniformParity f)
    (hs : ∑ r, f r = 0) : ¬ 8 ∣ count (par ∘ f) true := by
  have fr (w : B) : count (par ∘ f) (par w) = 4 * count f w := by
    rw [count_comp]
    refine (Finset.sum_congr rfl (g := fun _ => count f w)
      fun v hv => hu v w (Finset.mem_filter.mp hv).2).trans ?_
    rw [Finset.sum_const, card_filter_par (by decide : 1 ≤ 3), smul_eq_mul]
    rfl
  have ht := sum_count (par ∘ f)
  have h₀ : count (par ∘ f) false = 4 * count f 0 := fr 0
  have h₁ : count (par ∘ f) true = 4 * count f 1 := fr 1
  rw [Fintype.sum_bool, h₁, h₀, hc] at ht
  have value : (∑ v : B, (if par v then count f 1 else count f 0) • v) = 0 := by
    refine Eq.trans ?_ hs
    rw [← Finset.sum_fiberwise' Finset.univ f (fun v => v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const]
    change _ = count f v • v
    split
    · rename_i e
      rw [hu v 1 (by rw [e]; rfl)]
    · rename_i e
      rw [hu v 0 (by rw [par_zero]; exact Bool.eq_false_iff.mpr e)]
  have test : ∀ e o : Fin 4, e.val + o.val = 3 →
      (∑ v : B, (if par v then o.val else e.val) • v) = 0 → o.val = 1 ∨ o.val = 3 := by
    decide +kernel
  have h := test ⟨count f 0, by omega⟩ ⟨count f 1, by omega⟩
    (show count f 0 + count f 1 = 3 by omega) value
  simp only at h
  omega

private theorem zeros (hc : Fintype.card R = 12) (f : R → B)
    (hm : ∀ v, 4 ∣ count f v) (hz : 0 < count f 0)
    (ho : 8 ∣ count (par ∘ f) true) (hp : 0 < count (par ∘ f) true) :
    ∀ r, par (f r) = false → f r = 0 := by
  classical
  have ht := sum_count (par ∘ f)
  rw [Fintype.sum_bool, hc] at ht
  have sub : (Finset.univ.filter fun r => f r = 0) ⊆
      (Finset.univ.filter fun r => par (f r) = false) := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.mp hr).2, par_zero]⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    change count (par ∘ f) false ≤ count f 0
    have := hm 0
    omega)
  intro r hr
  have he : r ∈ Finset.univ.filter (fun r => f r = 0) := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
  exact (Finset.mem_filter.mp he).2

/-- Twelve tapes cannot meet the individual and pair conditions for B2A. -/
theorem not_twelve (hc : Fintype.card R = 12) (Y : Fin 4 → R → BitVec 3)
    (hm : ∀ i v, 4 ∣ count (Y i) v)
    (hp : ∀ i j, i ≠ j → UniformParity (fun r => Y i r + Y j r)) : False := by
  classical
  choose d hd using fun i => centre hc (Y i) (hm i)
  let Z (i : Fin 4) (r : R) := Y i r - d i
  have hu (i j : Fin 4) (hij : i ≠ j) : UniformParity (fun r => Z i r + Z j r) :=
    pair_translate _ _ (hp i j hij)
  have he (i) : ∑ r, Z i r = 0 := total_zero _ (hd i).1 (hd i).2.2
  have odd (i j : Fin 4) (hij : i ≠ j) :
      ¬ 8 ∣ count (par ∘ fun r => Z i r + Z j r) true :=
    odd_pair hc _ (hu i j hij) (by rw [Finset.sum_add_distrib, he, he, add_zero])
  have pos (i : Fin 4) : 0 < count (par ∘ Z i) true := by
    by_contra! h
    obtain ⟨j,hij⟩ := (show ∀ i : Fin 4, ∃ j, i ≠ j by decide) i
    have hn := (count_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero h)
    have e : (par ∘ fun r => Z i r + Z j r) = par ∘ Z j := by
      funext r
      have h₀ : par (Z i r) = false := Bool.eq_false_iff.mpr (hn r)
      simp [par_add, h₀]
    apply odd i j hij
    rw [e]
    exact (hd j).2.2
  have single (i) := zeros hc (Z i) (hd i).1 (hd i).2.1 (hd i).2.2 (pos i)
  let T := Finset.univ.filter fun v : B => par v = true
  let S (i : Fin 4) := (Finset.univ.image (Z i)).erase 0
  have small (i) : (S i).card ≤ 2 := by
    have hz : 0 ∈ Finset.univ.image (Z i) := by
      obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < count (Z i) 0 from (hd i).2.1)
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
    unfold S
    rw [Finset.card_erase_of_mem hz]
    have := support_bound (Z i) (hd i).1
    omega
  have cover (i j : Fin 4) (hij : i ≠ j) : T ⊆ S i ∪ S j := by
    have ht : 0 < count (par ∘ fun r => Z i r + Z j r) true :=
      Nat.pos_of_ne_zero fun h => odd i j hij (h.symm ▸ dvd_zero 8)
    obtain ⟨r,hr⟩ := Finset.card_pos.mp ht
    intro v hv
    have h₁ : par v = true := (Finset.mem_filter.mp hv).2
    have hne : v ≠ 0 := by intro e; rw [e, par_zero] at h₁; contradiction
    obtain ⟨s,hs⟩ := (hu i j hij).hit r v ((Finset.mem_filter.mp hr).2.trans h₁.symm)
    by_cases e : par (Z i s) = false
    · rw [single i s e, zero_add] at hs
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩⟩)
    · have hj : par (Z j s) = false := by
        rw [← hs, par_add, Bool.eq_true_of_not_eq_false e] at h₁
        simpa using h₁
      rw [single j s hj, add_zero] at hs
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩⟩)
  have disj (i j : Fin 4) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    have h := Finset.card_le_card (cover i j hij)
    have h₀ : T.card = 4 := card_filter_par (by decide : 1 ≤ 3) true
    have h₁ := Finset.card_union_add_card_inter (S i) (S j)
    have := small i
    have := small j
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (pos 2)
  have hv : Z 2 r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  have hs : Z 2 r ∈ S 2 := Finset.mem_erase.mpr ⟨by
    intro e
    rw [e] at hv
    exact absurd (Finset.mem_filter.mp hv).2 (by decide),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rcases Finset.mem_union.mp (cover 0 1 (by decide) hv) with h | h
  · exact Finset.disjoint_left.mp (disj 0 2 (by decide)) h hs
  · exact Finset.disjoint_left.mp (disj 1 2 (by decide)) h hs

end PairLaw

/-- Four shares of width three at order two need exactly sixteen B2A tapes. -/
theorem isLeast_card_isPINI_b2a_four_three :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec 3) R W),
        Implements G (xorEncoding 4 3) (addEncoding 4 (BitVec 3)) (fun s => s) ∧
          IsPINI G 2 ∧ Fintype.card R = c} 16 := by
  constructor
  · exact ⟨Fin 2 → EvenWord 3, Fin 4, inferInstance, inferInstance, inferInstance,
      evenMaskB2AAt (show 2 ≤ 3 by decide) 3, evenMaskB2AAt_implements _ _,
      evenMaskB2AAt_isPINI _ _, card_evenWords 2 3⟩
  rintro c ⟨R,W,_,_,_,G,hc,h,rfl⟩
  obtain ⟨hm,hp⟩ := PairLaw.b2a hc h
  have hd := (hp 0 1 (by decide)).dvd
  let Y (i : Fin 4) (r : R) := G.output (fun _ _ => 0) r 0 i
  by_contra hlt
  by_cases ht : Fintype.card R = 12
  · exact PairLaw.not_twelve ht Y hm hp
  refine PairLaw.not_binary_add Y ?_ hp
  intro i
  have := PairLaw.support_bound (Y i) (hm i)
  omega

variable {k : ℕ}

/-- At every positive width and order two on four shares, the square of
the B2A tape size is at least the cube of the even-word count. -/
theorem cube_le_card_sq_of_isPINI_b2a {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
    (hk : 1 ≤ k) {G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec k) R W}
    (hc : Implements G (xorEncoding 4 k) (addEncoding 4 (BitVec k)) fun s => s)
    (h : IsPINI G 2) : (2 ^ (k-1)) ^ 3 ≤ Fintype.card R ^ 2 := by
  obtain ⟨hm,hp⟩ := PairLaw.b2a_width hc h
  let Y (i : Fin 4) (r : R) := G.output (fun _ _ => 0) r 0 i
  let A := Finset.univ.image (Y 0)
  let B := Finset.univ.image (Y 1)
  obtain ⟨r⟩ := ‹Nonempty R›
  let S := Finset.univ.filter fun v : BitVec k => par v = par (Y 0 r + Y 1 r)
  have sub : S ⊆ (A ×ˢ B).image (fun p => p.1 + p.2) := by
    intro v hv
    obtain ⟨s,he⟩ := (hp 0 1 (by decide)).hit r v (Finset.mem_filter.mp hv).2.symm
    exact Finset.mem_image.mpr ⟨(Y 0 s, Y 1 s),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,he⟩
  have hs : 2 ^ (k-1) ≤ A.card * B.card := by
    have hh := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_product] at hh
    exact (card_filter_par hk _).symm.le.trans hh
  calc
    _ = 2 ^ (k-1) * (2 ^ (k-1) * 2 ^ (k-1)) := by rw [pow_succ, pow_two, mul_assoc]
    _ ≤ A.card * B.card * (2 ^ (k-1) * 2 ^ (k-1)) := Nat.mul_le_mul_right _ hs
    _ = (A.card * 2 ^ (k-1)) * (B.card * 2 ^ (k-1)) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul (PairLaw.support_bound (Y 0) (hm 0)) (PairLaw.support_bound (Y 1) (hm 1))

open Cslib.Circuits

/-- For four shares and order two a B2A needs two random words from width
three. The first width uses the exact minimum and larger widths use the cube bound. -/
theorem two_le_randCount_of_isPINI_b2a_four (hk : 3 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding 4 k) (addEncoding 4 (BitVec k))
      fun s => s)
    (h : IsPINI (c.toGadget (wordInterp k)) 2) : 2 ≤ c.randCount := by
  by_contra! hn
  by_cases he : k = 3
  · subst k
    have bound : 16 ≤ Fintype.card (Fin c.randCount → BitVec 3) :=
      isLeast_card_isPINI_b2a_four_three.2 ⟨_, _, inferInstance, inferInstance, inferInstance,
        c.toGadget (wordInterp 3), hc, h, rfl⟩
    rw [Fintype.card_fun, card_word, Fintype.card_fin] at bound
    have := Nat.pow_le_pow_right (by decide : 0 < 2 ^ 3) (show c.randCount ≤ 1 by omega)
    omega
  · have bound := cube_le_card_sq_of_isPINI_b2a (by omega) hc h
    rw [Fintype.card_fun, card_word, Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at bound
    have := Nat.mul_le_mul_left k (show c.randCount ≤ 1 by omega)
    rw [← Nat.mul_assoc] at bound
    omega

end Masking.PINILimits
