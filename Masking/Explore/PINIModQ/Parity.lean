/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ChangeNecessary
public import Masking.Explore.PINILimits.RandomSpace

/-!
# Tape parity for arithmetic residues to Boolean shares

At least three residues distinguish addition from XOR on a pair of unit
shares. Single-probe NI transfers the XOR of each pair of input families
to the outputs after adjoining the random tape.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINILimits PINIConv

variable {n k q t : ℕ} {R W : Type*}

/-- The output XOR gives the natural remainder on every canonical input and tape. -/
def CorrectA2BQ (q : ℕ) (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ (x : Fin 1 → Words n k) (r : R), ResidueShares q (x 0) →
    (xorSum (G.output x r 0)).toNat = (∑ j, (x 0 j).toNat) % q

private def bits (n k a b : ℕ) : Words (n+2) k :=
  Fin.cons (BitVec.ofNat k a) (Fin.cons (BitVec.ofNat k b) (fun _ => 0))

private theorem bits_good (n : ℕ) {a b : ℕ} (ha : a < 2^k) (hb : b < 2^k)
    (hq : a+b < q) : ResidueShares q (bits n k a b) ∧
      (∑ i, (bits n k a b i).toNat) % q = a+b := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;>
      simp [bits,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] <;> omega
  simp [bits,Fin.sum_univ_succ,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hq]

/-- At positive width and at least two shares, a nonempty tape and correctness
force the modulus to fit. The shares `2^k-1` and `1` suffice. -/
theorem CorrectA2BQ.fit [Nonempty R] {G : Gadget (Fin 1) (Fin 1) (n+2) (n+2) (BitVec k) R W}
    (hc : CorrectA2BQ q G) (hk : 0 < k) : q ≤ 2^k := by
  by_contra! h
  obtain ⟨r⟩ := ‹Nonempty R›
  have h1 := Nat.one_lt_two_pow hk.ne'
  obtain ⟨v,s⟩ := bits_good n (a := 2^k-1) (by omega) h1 (by omega : 2^k-1+1 < q)
  have e := (hc (fun _ => bits n k (2^k-1) 1) r v).trans s
  have u := (xorSum (G.output (fun _ => bits n k (2^k-1) 1) r 0)).isLt
  omega

/-- With at least two shares and `2 < q ≤ 2^k`, `CorrectA2BQ` and
positive-order NI force the finite tape space to have even cardinality. -/
theorem two_dvd_card_of_isNI_a2bQ [Fintype R]
    {G : Gadget (Fin 1) (Fin 1) (n+2) (n+2) (BitVec k) R W}
    (hq : 2 < q) (hk : q ≤ 2^k) (hc : CorrectA2BQ q G)
    (hs : IsNI G t) (ht : 1 ≤ t) : 2 ∣ Fintype.card R := by
  by_contra h
  have odd : Fintype.card R % 2 = 1 := by omega
  let word : BitVec k → XorWord k := fun v => v
  let m (a b : ℕ) : XorWord k :=
    ∑ r, ∑ j, word (G.output (fun _ => bits n k a b) r 0 j)
  have val (a b : ℕ) (ab : a+b < q) : m a b = word (BitVec.ofNat k (a+b)) := by
    obtain ⟨v,s⟩ := bits_good n (k := k) (by omega) (by omega) ab
    have e (r : R) : ∑ j, word (G.output (fun _ => bits n k a b) r 0 j) =
        word (BitVec.ofNat k (a+b)) := by
      refine (xorSum_eq_sum _).symm.trans (BitVec.eq_of_toNat_eq ?_)
      rw [hc _ _ v,s,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ab.trans_le hk)]
    unfold m
    rw [Finset.sum_congr rfl fun r _ => e r,Finset.sum_const,Finset.card_univ,xorWord_nsmul,
      ite_eq_left odd]
  let x := ![bits n k 0 0,bits n k 1 1]
  let y := ![bits n k 0 1,bits n k 1 0]
  have pair (i : Fin (n+2)) : ∃ e : Equiv.Perm (Fin 2), ∀ a, x a i = y (e a) i := by
    refine Fin.cases ⟨Equiv.refl _,by intro a; fin_cases a <;> rfl⟩ (fun j => ?_) i
    refine ⟨Equiv.swap 0 1,fun a => ?_⟩
    fin_cases a <;> simp [x,y,bits]
  have e := sum_of_paired hs ht word x y pair
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at e
  change m 0 0 + m 1 1 = m 0 1 + m 1 0 at e
  rw [val 0 0 (by omega),val 1 1 (by omega),val 0 1 (by omega),val 1 0 (by omega)] at e
  change 0#k ^^^ 2#k = 1#k ^^^ 1#k at e
  have z : 2#k = 0#k := by simpa using e
  have eq := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hq.trans_le hk),BitVec.toNat_zero] at eq
  omega

/-- With at least two shares and `2 < q ≤ 2^k`, a word circuit with
`CorrectA2BQ` and positive-order NI needs at least one random word. -/
theorem one_le_randCount_of_isNI_a2bQ (hq : 2 < q) (hk : q ≤ 2^k)
    (c : Rec.Circuit (n+2) k) (hc : CorrectA2BQ q (c.toGadget (wordInterp k)))
    (hs : IsNI (c.toGadget (wordInterp k)) t) (ht : 1 ≤ t) : 1 ≤ c.randCount := by
  have h := two_dvd_card_of_isNI_a2bQ hq hk hc hs ht
  by_contra! w
  simp [show c.randCount = 0 by omega] at h

end Masking.PINIModQ
