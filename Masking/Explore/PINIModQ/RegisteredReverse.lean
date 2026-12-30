/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalDirect
public import Masking.Explore.PINIMixed.StageFacts
public import Masking.Explore.PINIModQ.B2A
public import Masking.Explore.PINIModQ.Stable
public import Masking.Explore.PINIMixed.TableSelect
public import Masking.LowerBounds.AndCount.Words

/-!
# Registered conversion to canonical arithmetic words

Convert to a word sum with the interval tree. Retain the low
`Nat.clog 2 q` bits of each share. Each arithmetic mask occupies one
independent word at the start of the tape.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline

namespace RegReverse

/-- The mask for the least power of two at least as large as the modulus. -/
def bits (k q : ℕ) := BitVec.ofNat k (2^Nat.clog 2 q - 1)

/-- A literal and a bitwise AND share the cone of one input position. -/
def project (n k q : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  localStage 2 0 0 (fun x j => x 0 j &&& bits k q) fun b _ _ _ _ _ hs p => by
    let l := Table.lit b hs (bits k q)
    let t := binary .and hs (l.keep (p 0)) l.result
    exact (l.follow t).give (t.result.cast (fun _ => rfl) (Nat.max_zero _))

/-- The projection uses no random ports and no additional registers. -/
def convert (n k q : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  (MaskedSum.intervalConversion n k).seq (project n k q)

end RegReverse

/-- One register circuit with independent uniform word ports. -/
abbrev robustB2AQ (n k q : ℕ) : RegisteredConversion n k :=
  (RegReverse.convert n k q).indexedCircuit

/-- Each gate has the mark of its actual operation. -/
theorem robustB2AQ_marks (n k q : ℕ) :
    (robustB2AQ n k q).isReg = isRegGate (robustB2AQ n k q).program :=
  Stage.indexMarks_eq _

/-- All outputs select wires and all declared ports occur. -/
theorem robustB2AQ_valid (n k q : ℕ) :
    (robustB2AQ n k q).WellFormed ∧ (robustB2AQ n k q).Complete :=
  (RegReverse.convert n k q).valid

/-- Every order uses the glitch extension of the full circuit. -/
theorem robustB2AQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustB2AQ n k q).toGadget (regInterp (wordInterp k)))
      (robustB2AQ n k q).glitchExt t := by
  rw [robustB2AQ, Stage.indexedCircuit_eq]
  exact (RegReverse.convert n k q).secure t

/-- Uniform Boolean input sharings protect against fewer probes than shares. -/
theorem robustB2AQ_isRobustProbingSecure (n k q : ℕ) :
    IsRobustProbingSecure ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustB2AQ (n+1) k q).glitchExt (xorEncoding (n+1) k) n :=
  (robustB2AQ_isRobustPINI (n+1) k q n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Each output is a projection of the arithmetic word on the first tape block. -/
theorem robustB2AQ_output (n k q : ℕ) (x : Fin 1 → Words n k)
    (ρ : Words (robustB2AQ n k q).randCount k) (i : Fin 1) (j : Fin n) :
    ((robustB2AQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i j =
      ((robustRecB2A n k).toGadget (regInterp (wordInterp k))).output x
        (splitTape (robustRecB2A n k).randCount 0 ρ).1 i j &&& RegReverse.bits k q := by
  rw [Subsingleton.elim i 0]
  exact (congrFun ((RegReverse.convert n k q).output x ρ 0) j).trans
    (congrArg (fun a => a j &&& RegReverse.bits k q)
      ((MaskedSum.intervalConversion n k).output x
        (splitTape (robustRecB2A n k).randCount 0 ρ).1 0).symm)

namespace RegReverse

/-- Truncating to the required number of bits computes a binary remainder. -/
theorem low {k q : ℕ} (hk : q ≤ 2^k) (a : BitVec k) :
    (a &&& bits k q).toNat = a.toNat % 2^Nat.clog 2 q := by
  have h : 2^Nat.clog 2 q ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow hk)
  have pos : 0 < 2^Nat.clog 2 q := by positivity
  rw [bits, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2^Nat.clog 2 q - 1 < 2^k by omega), Nat.and_two_pow_sub_one_eq_mod]

/-- A divisor of the word alphabet size is already a power of two. -/
theorem binary {k q : ℕ} (hd : q ∣ 2^k) : 2^Nat.clog 2 q = q := by
  obtain ⟨m,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [Nat.clog_pow 2 m (by decide)]

end RegReverse

/-- For a divisor of the alphabet size, every input gives canonical output
words with the required sum in the residue ring. -/
theorem robustB2AQ_converts (n k q : ℕ) (hd : q ∣ 2^k) :
    Converts q ((robustB2AQ n k q).toGadget (regInterp (wordInterp k))) := by
  have hk := Nat.le_of_dvd (by positivity) hd
  have hq := Nat.pos_of_dvd_of_pos hd (by positivity)
  intro x ρ
  let r := (splitTape (robustRecB2A n k).randCount 0 ρ).1
  let y := ((robustRecB2A n k).toGadget (regInterp (wordInterp k))).output x r 0
  have hy : ∑ i, y i = xorSum (x 0) := robustRecB2A_implements n k x r 0
  simp only [ResidueShares, robustB2AQ_output, RegReverse.low hk, RegReverse.binary hd,
    ZMod.natCast_mod]
  refine ⟨fun _ => Nat.mod_lt _ hq, ?_⟩
  change ∑ j, ((y j).toNat : ZMod q) = _
  rw [← Nat.cast_sum, ← hy, toNat_sum_words, ← ZMod.natCast_mod (_ % 2^k) q,
    Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

/-- At a canonical secret the arithmetic sum reduces to the exact input value. -/
theorem robustB2AQ_correct (n k q : ℕ) (hd : q ∣ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustB2AQ n k q).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < q) :
    let y := ((robustB2AQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i
    ResidueShares q y ∧ (∑ j, (y j).toNat) % q = (xorSum (x 0)).toNat := by
  simpa only [Nat.mod_eq_of_lt hx] using (robustB2AQ_converts n k q hd).toNat x ρ i

/-- For every fitting positive modulus, this is the exact domain for
canonical secrets. Even a weak correctness condition forces divisibility
at two or more shares. -/
theorem robustB2AQ_correct_iff (n k q : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) :
    (∀ x ρ, (xorSum (x 0)).toNat < q →
      let y := ((robustB2AQ n k q).toGadget (regInterp (wordInterp k))).output x ρ 0
      ResidueShares q y ∧ (∑ j, (y j).toNat) % q = (xorSum (x 0)).toNat) ↔
      n ≤ 1 ∨ q ∣ 2^k := by
  constructor
  · intro h
    let c := robustB2AQ n k q
    have hc : CorrectB2AQ q ((stable c).toGadget (wordInterp k)) := by
      rw [stable_gadget]
      intro x ρ hx
      rw [← Nat.cast_sum, ← (h x ρ hx).2, ZMod.natCast_mod]
      rfl
    have v := robustB2AQ_valid n k q
    exact ((exists_pini_b2aQ_all_iff n k q 1 hq hk).mp
      ⟨stable c,v.1,v.2,hc,stable_isPINI c (robustB2AQ_isRobustPINI n k q 1)⟩).imp_right
        (fun h' => h'.resolve_left (by decide))
  rintro (hn|hd) x ρ hx
  · interval_cases n
    · simp [ResidueShares]
    · let r := (splitTape (robustRecB2A 1 k).randCount 0 ρ).1
      have e : ∑ i, ((robustRecB2A 1 k).toGadget (regInterp (wordInterp k))).output x r 0 i =
          xorSum (x 0) := robustRecB2A_implements 1 k x r 0
      rw [Fin.sum_univ_one] at e
      unfold r at e
      have lt := hx.trans_le (Nat.le_pow_clog (b := 2) (by decide) q)
      simp only [ResidueShares, Fin.forall_fin_one, Fin.sum_univ_one, robustB2AQ_output,
        RegReverse.low hk, e, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hx,
        hx, and_self]
  · exact robustB2AQ_correct n k q hd x ρ 0 hx

end Masking.PINIModQ
