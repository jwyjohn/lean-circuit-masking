/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Bounds

/-!
# Fixed gate counts for low bits and restricted secrets

A truncated carry differs from the true carry exactly when a carry enters
a run of propagating positions that is too long. While the carry is set,
each such position is a zero bit of the sum. The second share consisting
of all ones realizes every possible incoming carry at a fixed secret.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ}

/-- A prefix of the carry recursion agrees with addition. -/
theorem carry_prefix (a r : BitVec k) (i n : ℕ) (hi : i < k) (hn : i ≤ n) :
    (goubinU a r n).getLsbD i = BitVec.carry i a r false := by
  induction i generalizing n with
  | zero => cases n <;> simp [goubinU]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [goubinU, BitVec.getLsbD_shiftLeft, carry_succ_eq_majority]
      simp [hi, ih n (by omega) (by omega)]
      cases a.getLsbD i <;> cases r.getLsbD i <;> cases BitVec.carry i a r false <;> rfl

private theorem correct_bit (a r : BitVec k) (i n : ℕ) (hi : i < k) :
    (a ^^^ r ^^^ goubinU a r n).getLsbD i = (a + r).getLsbD i ↔
      (goubinU a r n).getLsbD i = BitVec.carry i a r false := by
  rw [getLsbD_add_eq_carry a r i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    Bool.xor_right_inj]

/-- Truncating the decoded result to `w` bits gives the truncated sum. -/
theorem low_bits (e m w : ℕ) (hw : w ≤ k) (h : w ≤ 2 + m * 2 ^ e) (a r γ : BitVec k) :
    ((xorEncoding 2 k).decode (((circuit k e m).toGadget (wordInterp k)).output
      (fun _ => ![a,r]) (fun _ => γ) 0)).setWidth w = (a + r).setWidth w := by
  rw [decoded]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := (correct_bit a r i (m * 2 ^ e + 1) (by omega)).mpr
    (carry_prefix a r _ _ (by omega) (by omega))
  simp only [BitVec.getLsbD_setWidth, hb]

/-- Use the parameters selected at width `w` on words of any width `k`. -/
def lowCircuit (w k : ℕ) := circuit k (exponent w) (rounds w (exponent w))

/-- The cost of computing `w` low bits is independent of the ambient width. -/
theorem lowCircuit_spec (w k : ℕ) (hw : w ≤ k) :
    (lowCircuit w k).size = gates w ∧ (lowCircuit w k).WellFormed ∧
    IsProbingSecure ((lowCircuit w k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 ∧
    ∀ a r γ : BitVec k, ((xorEncoding 2 k).decode
      (((lowCircuit w k).toGadget (wordInterp k)).output
        (fun _ => ![a,r]) (fun _ => γ) 0)).setWidth w = (a + r).setWidth w :=
  ⟨size _ _ _, wellFormed _ _ _, isProbingSecure _ _ _,
    low_bits _ _ _ hw ((rounds_le_iff _ _ _).mp le_rfl)⟩

/-- The bits from position `j` through position `j+n-1` are zero. -/
def Zeros (x : BitVec k) (j n : ℕ) : Prop :=
  ∀ i, j ≤ i → i < j+n → x.getLsbD i = false

/-- Every run of `n` zeros strictly below the top bit has only ones below it. -/
def Allowed (x : BitVec k) (n : ℕ) : Prop :=
  ∀ j, j+n < k → Zeros x j n → ∀ i, i < j → x.getLsbD i = true

private theorem zeros_succ (x : BitVec k) (j n : ℕ) :
    Zeros x j (n+1) ↔ Zeros x j n ∧ x.getLsbD (j+n) = false := by
  constructor
  · intro h
    exact ⟨fun i h₁ h₂ => h i h₁ (by omega), h _ (by omega) (by omega)⟩
  · rintro ⟨h, ht⟩ i h₁ h₂
    by_cases he : i = j+n
    · exact he.symm ▸ ht
    · exact h i h₁ (by omega)

private theorem carry_step (a r : BitVec k) (i n : ℕ) (hi : i+1 < k) :
    (goubinU a r (n+1)).getLsbD (i+1) ≠ BitVec.carry (i+1) a r false ↔
    (goubinU a r n).getLsbD i ≠ BitVec.carry i a r false ∧
      (a.getLsbD i ^^ r.getLsbD i) = true := by
  rw [goubinU, BitVec.getLsbD_shiftLeft, carry_succ_eq_majority, Nat.add_sub_cancel,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases r.getLsbD i <;> cases BitVec.carry i a r false <;>
    cases (goubinU a r n).getLsbD i <;> simp [hi]

private theorem missing_true (a r : BitVec k) (j n : ℕ) (hj : j+n < k)
    (h : (goubinU a r n).getLsbD (j+n) ≠ BitVec.carry (j+n) a r false) :
    BitVec.carry (j+n) a r false = true := by
  induction n with
  | zero => simpa [goubinU] using h
  | succ n ih =>
    obtain ⟨hm, hp⟩ := (carry_step a r (j+n) n hj).mp h
    change BitVec.carry (j+n+1) a r false = true
    rw [carry_succ_eq_majority, ih (by omega) hm, hp]
    simp

/-- Exact condition for a missed carry at bit `j+n`. -/
theorem missing_iff (a r : BitVec k) (j n : ℕ) (hj : j+n < k) :
    (goubinU a r n).getLsbD (j+n) ≠ BitVec.carry (j+n) a r false ↔
      BitVec.carry j a r false = true ∧ Zeros (a+r) j n := by
  induction n with
  | zero =>
    simp [goubinU, Zeros]
    intro _ i h₁ h₂
    omega
  | succ n ih =>
    rw [← Nat.add_assoc j n 1, carry_step a r (j+n) n hj, zeros_succ, ← and_assoc,
      ← ih (by omega)]
    refine and_congr_right fun hm => ?_
    rw [getLsbD_add_eq_carry _ _ _ (by omega), missing_true a r j n (by omega) hm]
    simp

private theorem no_borrow (x r : BitVec k) (j : ℕ) (h : ∀ i, i < j → x.getLsbD i = true) :
    borrow x r j = false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [borrow_succ, h j (by omega), ih (fun i hi => h i (by omega))]
    simp

private theorem no_borrow_ones (x : BitVec k) (j : ℕ) (hj : j ≤ k)
    (h : borrow x (BitVec.allOnes k) j = false) : ∀ i, i < j → x.getLsbD i = true := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    have hj' : j < k := hj
    rw [borrow_succ, BitVec.getLsbD_allOnes, decide_eq_true hj'] at h
    cases he : x.getLsbD j <;> simp [he] at h
    intro i hi
    by_cases hij : i = j
    · exact hij.symm ▸ he
    · exact ih hj'.le h i (by omega)

private theorem allowed_of_ones (x : BitVec k) (n : ℕ)
    (he : (x - BitVec.allOnes k) ^^^ BitVec.allOnes k ^^^
      goubinU (x - BitVec.allOnes k) (BitVec.allOnes k) n = x) : Allowed x n := by
  intro j hj hz
  let r := BitVec.allOnes k
  have hc := (correct_bit (x-r) r (j+n) n hj).mp (by unfold r; rw [he, sub_add_cancel])
  apply no_borrow_ones x j (by omega)
  rw [borrow_eq_carry_sub _ _ _ (by omega)]
  by_contra! hb
  exact ((missing_iff (x-r) r j n hj).mpr
    ⟨by simpa [r] using hb, by rwa [sub_add_cancel]⟩) hc

/-- A fixed number of carry steps suffices for every sharing of precisely these secrets. -/
theorem allowed_iff (x : BitVec k) (n : ℕ) :
    Allowed x n ↔ ∀ a r, a + r = x → a ^^^ r ^^^ goubinU a r n = x := by
  constructor
  · rintro h a r rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    apply (correct_bit _ _ _ _ hi).mpr
    by_cases hn : i ≤ n
    · exact carry_prefix _ _ _ _ hi hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_ge hn)
    by_contra he
    obtain ⟨hc, hz⟩ := (missing_iff a r j n hi).mp he
    have hb := no_borrow (a+r) r j (h j hi hz)
    rw [borrow_eq_carry_sub _ _ _ (by omega), add_sub_cancel_right, hc] at hb
    contradiction
  · exact fun h => allowed_of_ones x n (h _ _ (sub_add_cancel _ _))

/-- For fixed `e` and `m`, characterize full conversion of a secret for all sharings.
The single probe guarantee holds on the entire input space. -/
theorem restricted_iff (x : BitVec k) (e m : ℕ) :
    Allowed x (m * 2 ^ e + 1) ↔ ∀ a r γ : BitVec k, a + r = x →
      (xorEncoding 2 k).decode (((circuit k e m).toGadget (wordInterp k)).output
        (fun _ => ![a,r]) (fun _ => γ) 0) = x := by
  rw [allowed_iff]
  simp only [decoded, forall_const]

/-- A single input mask and a single fresh word decide whether the circuit works
for all sharings of a fixed secret. -/
theorem ones_test (x : BitVec k) (e m : ℕ) :
    Allowed x (m * 2 ^ e + 1) ↔
      (xorEncoding 2 k).decode (((circuit k e m).toGadget (wordInterp k)).output
        (fun _ => ![x - BitVec.allOnes k,BitVec.allOnes k]) (fun _ => 0) 0) = x := by
  rw [decoded]
  exact ⟨fun h => (allowed_iff x _).mp h _ _ (sub_add_cancel _ _), allowed_of_ones x _⟩

/-- With no adjacent zeros below the top bit, eighteen gates suffice at every width. -/
theorem eighteen (x : BitVec k)
    (hx : ∀ j, j+2 < k → x.getLsbD j = true ∨ x.getLsbD (j+1) = true) :
    (circuit k 0 1).size = 18 ∧
    IsProbingSecure ((circuit k 0 1).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 ∧
    ∀ a r γ : BitVec k, a + r = x →
      (xorEncoding 2 k).decode (((circuit k 0 1).toGadget (wordInterp k)).output
        (fun _ => ![a,r]) (fun _ => γ) 0) = x := by
  refine ⟨size k 0 1, isProbingSecure k 0 1, (restricted_iff x 0 1).mp ?_⟩
  change Allowed x 2
  intro j hj hz
  have h := hx j hj
  rw [hz j le_rfl (by omega), hz (j+1) (by omega) (by omega)] at h
  simp at h

end Masking.A2BCostAlt
