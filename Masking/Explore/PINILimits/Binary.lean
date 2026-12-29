/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.PairLaw
public import Masking.Explore.PINILimits.Eight

/-!
# Excluding two values per output

At a fixed tape subtract the reference value of each output in its group.
When each output takes at most two values, the other value is one word.
Every pair of these words must generate the four even residues by subset
sums. This cannot hold for four words under XOR or three under addition.
-/

@[expose] public section

namespace Masking.PINILimits

namespace PairLaw

variable {R : Type*} [Fintype R]

private abbrev B := BitVec 3

/-- Marginal divisibility bounds the number of values. -/
theorem support_bound {k : ℕ} (f : R → BitVec k) {m : ℕ} (h : ∀ v, m ∣ count f v) :
    (Finset.univ.image f).card * m ≤ Fintype.card R := by
  rw [← sum_count f, show (Finset.univ.image f).card * m =
      ∑ _ ∈ Finset.univ.image f, m by simp]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  intro v hv
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hv
  exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
    (h (f r))

private theorem two (f : R → B) (r : R) (hc : (Finset.univ.image f).card ≤ 2) :
    ∃ y, ∀ s, f s = f r ∨ f s = y := by
  let T := (Finset.univ.image f).erase (f r)
  have ht : T.card ≤ 1 := by
    rw [show T = _ from rfl, Finset.card_erase_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ r))]
    omega
  by_cases h : T.Nonempty
  · obtain ⟨v,hv⟩ := h
    exact ⟨v,fun s => or_iff_not_imp_left.mpr fun ne =>
      Finset.card_le_one.mp ht _ (Finset.mem_erase.mpr
        ⟨ne,Finset.mem_image_of_mem f (Finset.mem_univ s)⟩) _ hv⟩
  · exact ⟨0,fun s => or_iff_not_imp_left.mpr fun ne =>
      (h ⟨_,Finset.mem_erase.mpr ⟨ne,Finset.mem_image_of_mem f (Finset.mem_univ s)⟩⟩).elim⟩

/-- Every even word occurs as a difference from a fixed pair value. -/
theorem UniformParity.hit {k : ℕ} {f : R → BitVec k} (h : UniformParity f) (r : R) (v : BitVec k)
    (hv : par (f r) = par v) : ∃ s, f s = v := by
  by_contra! hn
  exact (count_eq_zero_iff f _).mp ((h _ _ hv).trans ((count_eq_zero_iff f _).mpr hn)) r rfl

/-- The total number of tapes is a multiple of four. -/
theorem UniformParity.dvd {f : R → BitVec 3} (h : UniformParity f) : 4 ∣ Fintype.card R := by
  have hh : EvenInvariant (fun r (_ : Fin 1) => f r) := by
    intro u v e
    have eq (a : Fin 1 → BitVec 3) : count (fun r (_ : Fin 1) => f r) a = count f (a 0) := by
      unfold count
      congr 1
      ext r
      simp [funext_iff]
    rw [eq, eq]
    exact h _ _ (e 0)
  exact hh.dvd_card

private abbrev spans (op : B → B → B) (x y : B) :=
  ∀ v : B, par v = false → v = 0 ∨ v = x ∨ v = y ∨ v = op x y

private theorem no_xor : ∀ a b c d : B, ¬ (spans (· ^^^ ·) a b ∧ spans (· ^^^ ·) a c ∧
    spans (· ^^^ ·) a d ∧ spans (· ^^^ ·) b c ∧ spans (· ^^^ ·) b d ∧
    spans (· ^^^ ·) c d) := by
  have small : ∀ x y : B, spans (· ^^^ ·) x y →
      (x = 2 ∨ x = 4 ∨ x = 6) ∧ (y = 2 ∨ y = 4 ∨ y = 6) ∧ x ≠ y := by decide +kernel
  rintro a b c d ⟨ab,ac,ad,bc,bd,cd⟩
  obtain ⟨ha,hb,e₁⟩ := small a b ab
  obtain ⟨_,hc,e₂⟩ := small a c ac
  obtain ⟨_,hd,e₃⟩ := small a d ad
  have e₄ := (small b c bc).2.2
  have e₅ := (small b d bd).2.2
  have e₆ := (small c d cd).2.2
  grind

private theorem no_add : ∀ a b c : B, ¬ (spans (· + ·) a b ∧ spans (· + ·) a c ∧
    spans (· + ·) b c) := by decide +kernel

private theorem excluded [Nonempty R] (Y : Fin 4 → R → B)
    (hs : ∀ i, (Finset.univ.image (Y i)).card ≤ 2) (op : B → B → B)
    (hp : ∀ i j, i ≠ j → UniformParity (fun r => op (Y i r) (Y j r)))
    (hpar : ∀ x y, par (op x y) = (par x ^^ par y))
    (hcomm : ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d))
    (hz : ∀ v, op 0 v = v ∧ op v 0 = v)
    (hinv : ∀ a b, ∃ d, b = op a d)
    (hc : ∀ a, Function.Injective (op a)) :
    ∃ d : Fin 4 → B, ∀ i j, i ≠ j → spans op (d i) (d j) := by
  obtain ⟨r⟩ := ‹Nonempty R›
  choose w hw using fun i => two (Y i) r (hs i)
  choose d hd using fun i => hinv (Y i r) (w i)
  have val (i : Fin 4) (s : R) : ∃ v, (v = 0 ∨ v = d i) ∧ Y i s = op (Y i r) v := by
    rcases hw i s with e | e
    · exact ⟨0, .inl rfl, e.trans (hz _).2.symm⟩
    · exact ⟨d i, .inr rfl, e.trans (hd i)⟩
  refine ⟨d, fun i j hij v hv => ?_⟩
  obtain ⟨s,he⟩ := (hp i j hij).hit r (op (op (Y i r) (Y j r)) v) (by rw [hpar _ v, hv]; simp)
  obtain ⟨a,ha,ea⟩ := val i s
  obtain ⟨b,hb,eb⟩ := val j s
  rw [ea, eb, hcomm] at he
  rw [← hc _ he]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .inl (hz 0).1
  · exact .inr (.inr (.inl (hz _).1))
  · exact .inr (.inl (hz _).2)
  · exact .inr (.inr (.inr rfl))

/-- Pair sum uniformity rules out two or fewer values per output. -/
theorem not_binary_add [Nonempty R] (Y : Fin 4 → R → BitVec 3)
    (hs : ∀ i, (Finset.univ.image (Y i)).card ≤ 2)
    (hp : ∀ i j, i ≠ j → UniformParity (fun r => Y i r + Y j r)) : False := by
  obtain ⟨d,h⟩ := excluded Y hs (· + ·) hp par_add (by decide +kernel) (by decide)
    (fun a b => ⟨b-a, by simp⟩) (fun _ _ _ he => add_left_cancel he)
  exact no_add (d 0) (d 1) (d 2) ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩

/-- Pair XOR uniformity rules out two or fewer values per output. -/
theorem not_binary_xor [Nonempty R] (Y : Fin 4 → R → BitVec 3)
    (hs : ∀ i, (Finset.univ.image (Y i)).card ≤ 2)
    (hp : ∀ i j, i ≠ j → UniformParity (fun r => Y i r ^^^ Y j r)) : False := by
  obtain ⟨d,h⟩ := excluded Y hs (· ^^^ ·) hp par_xor (by decide +kernel) (by decide)
    (by decide) (by unfold Function.Injective; decide +kernel)
  exact no_xor (d 0) (d 1) (d 2) (d 3) ⟨h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 1 2 (by decide),h 1 3 (by decide),h 2 3 (by decide)⟩

end PairLaw

/-- Four shares of width three at order two need exactly eight A2B tapes. -/
theorem isLeast_card_isPINI_a2b_four_three :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
        (G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec 3) R W),
        Implements G (addEncoding 4 (BitVec 3)) (xorEncoding 4 3) (fun s => s) ∧
          IsPINI G 2 ∧ Fintype.card R = c} 8 := by
  constructor
  · exact ⟨BitVec 3, Fin 4, inferInstance, inferInstance, inferInstance, eightA2B 0,
      eightA2B_implements 0, eightA2B_isPINI 0, card_word 3⟩
  rintro c ⟨R,W,_,_,_,G,hc,h,rfl⟩
  obtain ⟨hm,hp⟩ := PairLaw.a2b hc h
  have hd := (hp 0 1 (by decide)).dvd
  by_contra hlt
  refine PairLaw.not_binary_xor (fun i r => G.output (fun _ _ => 0) r 0 i) ?_ hp
  intro i
  have := PairLaw.support_bound (fun r => G.output (fun _ _ => 0) r 0 i) (hm i)
  omega

end Masking.PINILimits
