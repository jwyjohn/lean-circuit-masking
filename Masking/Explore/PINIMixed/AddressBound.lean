/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.MessageBound
import Masking.Security.Folklore.XorSum

/-!
# A2B with an XOR address and a permuted message

Adding half the modulus minus one tests whether a low address is
nonzero. Moving the address zero to each nonzero low address in turn
forces all high-bit patterns on those addresses.
With b = y XOR r, the only views are L(x,p,b) and R(y,r,S(x,r,p)).
For fixed x and r, S permutes the pad p.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table.Exchange
variable {k : ℕ}

private abbrev Index (k : ℕ) := Fin (2^(k-1)-1)

private def addrLow (i : Index k) := BitVec.ofNat k (i.val+1)

private theorem half (hk : 1 ≤ k) : 2^k = 2 * 2^(k-1) := by
  rw [← pow_succ',Nat.sub_add_cancel hk]

private theorem valueLow (hk : 1 ≤ k) (i : Index k) : (addrLow i).toNat = i.val+1 := by
  rw [addrLow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := half hk
  have := i.isLt
  omega

private theorem low (hk : 1 ≤ k) (i : Index k) : (addrLow i).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt,valueLow hk,half hk]
  have := i.isLt
  omega

private def pivot (k : ℕ) := BitVec.ofNat k (2^(k-1)-1)

private theorem threshold (hk : 1 ≤ k) (b : BitVec k) (hb : b.msb = false) :
    (pivot k + b).msb = decide (b ≠ 0) := by
  have e := half hk
  have hn := Nat.two_pow_pos (k-1)
  rw [BitVec.msb_eq_false_iff_two_mul_lt] at hb
  have hp : (pivot k).toNat = 2^(k-1)-1 := by
    rw [pivot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff,BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq,
    BitVec.toNat_add,hp,Nat.mod_eq_of_lt (by omega)]
  have : b = 0 ↔ b.toNat = 0 := ⟨fun h => by simp [h],fun h => BitVec.eq_of_toNat_eq h⟩
  rw [ne_eq,this]
  omega

private theorem logic : ∀ a b c u v z : Bool,
    (a ^^ u) = false → (c ^^ u) = true → (c ^^ v) = (!z) →
    (b ^^ v) = false → b = (a ^^ z) := by decide

private theorem patterns {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    (f : A → I → Bool)
    (step : ∀ p j, ∃ q, ∀ i, f q i = (f p i ^^ decide (i = j))) :
    2^Fintype.card I ≤ Fintype.card A := by
  obtain ⟨p₀⟩ := ‹Nonempty A›
  have reach (s : Finset I) : ∃ q, ∀ i, f q i = (f p₀ i ^^ decide (i ∈ s)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p₀,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := step p j
      refine ⟨q,fun i => ?_⟩
      by_cases h : i = j
      · subst i
        simp [hq,hp,hj]
      simp [hq,hp,h]
  have onto : Function.Surjective f := by
    intro g
    obtain ⟨q,hq⟩ := reach (Finset.univ.filter fun i => f p₀ i ≠ g i)
    refine ⟨q,funext fun i => ?_⟩
    simp only [hq,Finset.mem_filter,Finset.mem_univ,true_and]
    cases f p₀ i <;> cases g i <;> simp
  simpa only [Fintype.card_fun,Fintype.card_bool] using Fintype.card_le_of_surjective f onto

/-- In this exchange, the first message must encode an arbitrary bit for
each nonzero address below half the modulus. -/
theorem a2b_pad_lower {A : Type} [Fintype A] [Nonempty A] (hk : 1 ≤ k)
    (S : BitVec k → BitVec k → A → A)
    (L : BitVec k → A → BitVec k → BitVec k) (R : BitVec k → BitVec k → A → BitVec k)
    (hs : ∀ x r, Function.Injective (S x r))
    (h : ∀ x y r p, L x p (y ^^^ r) ^^^ R y r (S x r p) = x + y) :
    2^(2^(k-1)-1) ≤ Fintype.card A := by
  suffices 2^Fintype.card (Index k) ≤ Fintype.card A by simpa [Index] using this
  apply patterns (fun p i => (L 0 p (addrLow i)).msb)
  intro p j
  let r := addrLow j
  let x := pivot k
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (hs x 0) (S 0 0 p)
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective (hs 0 r) (S x r a)
  refine ⟨q,fun i => ?_⟩
  let b := addrLow i
  have hb : b.msb = false := low hk i
  have hr : (b ^^^ r).msb = false := by rw [BitVec.msb_xor,hb,low hk]; rfl
  have e : b ^^^ r = 0 ↔ i = j := by
    change b ^^^ r = 0#k ↔ _
    rw [BitVec.xor_eq_zero_iff]
    refine ⟨fun he => ?_,congrArg addrLow⟩
    have hv := congrArg BitVec.toNat he
    rw [valueLow hk i,valueLow hk j] at hv
    exact Fin.ext (by omega)
  have n : b ≠ 0 := by
    intro he
    have hv : b.toNat = i.val+1 := valueLow hk i
    rw [he] at hv
    simp at hv
  have h₀ := congrArg BitVec.msb (h 0 b 0 p)
  have h₁ := congrArg BitVec.msb (h x b 0 a)
  have h₂ := congrArg BitVec.msb (h x (b ^^^ r) r a)
  have h₃ := congrArg BitVec.msb (h 0 (b ^^^ r) r q)
  have cancel : b ^^^ r ^^^ r = b := by rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [xor_zero_word,BitVec.msb_xor,zero_add,hb] at h₀
  rw [xor_zero_word,ha,BitVec.msb_xor,threshold hk b hb,decide_eq_true n] at h₁
  rw [cancel,BitVec.msb_xor,threshold hk _ hr] at h₂
  simp only [ne_eq,e,decide_not] at h₂
  rw [cancel,hq,BitVec.msb_xor,zero_add,hr] at h₃
  exact logic _ _ _ _ _ _ h₀ h₁ h₂ h₃

/-- For these exchange views the first message in m word registers needs
at least half the address space minus one bits. -/
theorem a2b_registers_lower {m : ℕ} (hk : 1 ≤ k)
    (S : BitVec k → BitVec k → (Fin m → BitVec k) → Fin m → BitVec k)
    (L : BitVec k → (Fin m → BitVec k) → BitVec k → BitVec k)
    (R : BitVec k → BitVec k → (Fin m → BitVec k) → BitVec k)
    (hs : ∀ x r, Function.Injective (S x r))
    (h : ∀ x y r p, L x p (y ^^^ r) ^^^ R y r (S x r p) = x + y) :
    2^(k-1)-1 ≤ k*m := by
  have hc := a2b_pad_lower hk S L R hs h
  rw [Fintype.card_fun,Fintype.card_fin,PINILimits.card_word,← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- For these exchange views a one-word pad permits A2B only through width three. -/
theorem not_implements_a2b (E : Exchange k) (hk : 4 ≤ k) :
    ¬ Implements (E.layout.circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) := by
  intro h
  have hc := a2b_pad_lower (by omega : 1 ≤ k)
    (fun x r p => E.send.eval ![x,r,p]) (fun x p b => E.left.eval ![x,p,b])
    (fun y r a => E.right.eval ![y,r,a]) E.inj (by
      intro x y r p
      have he := h (fun _ => ![x,y]) ![r,p] 0
      rw [E.layout.output] at he
      simp only [xorEncoding,addEncoding,Fin.sum_univ_two,xorSum_two] at he
      exact he)
  rw [PINILimits.card_word,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  suffices k + 1 < 2^(k-1) by omega
  clear hc h E
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = k-1+1 by omega,pow_succ]
    omega

end Masking.PINIMixed.Pipeline.Table.Exchange
