/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Scale
public import Masking.Explore.PINIJoined.IntervalPaths

/-!
# Compression of arithmetic residues to a Boolean sharing

The inputs and random ports use the working width `k`. Each row multiplies
its canonical representative by a public reciprocal. One bias, one word
conversion and one logical shift per row give the compressed sharing.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline Compress

/-- One registered program with output width `d` inside the working word. -/
abbrev robustCompressQ (n k q d : ℕ) : RegisteredConversion n k :=
  (program n k q d).stage.indexedCircuit

/-- The ordinary circuit removes the registers from the same program. -/
def compressQ (n k q d : ℕ) : Rec.Circuit n k :=
  eraseRegisters (robustCompressQ n k q d)

/-- The compressed value must hold on each tape and canonical input. -/
def CorrectCompression {n k : ℕ} {R W : Type*} (q d : ℕ)
    (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ x r i, ResidueShares q (x 0) → (xorSum (G.output x r i)).toNat =
    compressValue q d ((∑ j, (x 0 j).toNat)%q)

/-- An arithmetic test on the interval of attainable sums. For `d < k`
it counts the excess quotient steps, including possible wraparound. -/
def Compress.Domain (n k q d : ℕ) : Prop :=
  n = 0 ∨ ∀ s ≤ n*(min q (2^k)-1),
    if d < k then extra k q d s % 2^d = 0
    else readout k q d s = compressValue q d (s%q)

/-- Valid wire selectors, complete input ports and correct register marks. -/
theorem robustCompressQ_valid (n k q d : ℕ) :
    let c := robustCompressQ n k q d
    c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program :=
  ⟨(program n k q d).stage.valid.1,(program n k q d).stage.valid.2,Stage.indexMarks_eq _⟩

/-- The ordinary circuit retains all source ports and valid outputs. -/
theorem compressQ_valid (n k q d : ℕ) :
    (compressQ n k q d).WellFormed ∧ (compressQ n k q d).Complete := by
  obtain ⟨a,b,_⟩ := robustCompressQ_valid n k q d
  exact eraseRegisters_valid _ ⟨a,b⟩

/-- All orders refer to the glitch extension of the compiled program. -/
theorem robustCompressQ_isRobustPINI (n k q d t : ℕ) :
    IsRobustPINI ((robustCompressQ n k q d).toGadget (regInterp (wordInterp k)))
      (robustCompressQ n k q d).glitchExt t := by
  rw [robustCompressQ,Stage.indexedCircuit_eq]
  exact (program n k q d).stage.secure t

/-- PINI at every order for arbitrary word inputs. -/
theorem compressQ_isPINI (n k q d t : ℕ) :
    IsPINI ((compressQ n k q d).toGadget (wordInterp k)) t :=
  eraseRegisters_isPINI (robustCompressQ_isRobustPINI n k q d t)

/-- On a fitting positive modulus both circuits protect uniform canonical inputs. -/
theorem compression_probing (n k q d : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsResidueProbingSecure q (compressQ (n+1) k q d) n ∧
    RobustCanonicalProbing q
      ((robustCompressQ (n+1) k q d).toGadget (regInterp (wordInterp k)))
      (robustCompressQ (n+1) k q d).glitchExt n :=
  ⟨probing_of_isNI hk (compressQ_isPINI _ _ _ _ _).isNI,
   robustCanonical_of_ni hk (robustCompressQ_isRobustPINI _ _ _ _ _).isRobustNI⟩

/-- Exact readout on every tuple and tape, including narrow words. -/
theorem robustCompressQ_raw (n k q d : ℕ) (x : Fin 1 → Words n k)
    (r : Words (robustCompressQ n k q d).randCount k) (i : Fin 1) :
    (xorSum (((robustCompressQ n k q d).toGadget (regInterp (wordInterp k))).output x r i)).toNat =
      if n = 0 then 0 else readout k q d (∑ j, (x 0 j).toNat) := by
  let a := program n k q d
  have e := (congrArg xorSum (a.stage.output x r i)).trans (a.correct x r i)
  refine (congrArg BitVec.toNat e).trans ?_
  split
  · subst n
    simp
  · rename_i hn
    rw [prepare_sum q d (x 0) (Nat.pos_of_ne_zero hn), BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rfl

/-- For every positive modulus the interval test is necessary and sufficient. -/
theorem robustCompressQ_correct_iff (n k q d : ℕ) (hq : 0 < q) :
    CorrectCompression q d ((robustCompressQ n k q d).toGadget (regInterp (wordInterp k))) ↔
      Compress.Domain n k q d := by
  have test (s : ℕ) : (if d < k then extra k q d s % 2^d = 0
      else readout k q d s = compressValue q d (s%q)) ↔
      readout k q d s = compressValue q d (s%q) := by
    split
    · exact (readout_iff hq (by assumption) s).symm
    · rfl
  constructor
  · intro hc
    by_cases hn : n = 0
    · exact Or.inl hn
    refine Or.inr fun s hs => (test _).mpr ?_
    obtain ⟨x,hx,e⟩ := realize (lt_min hq (by positivity)) (min_le_right _ (2^k)) hs
    have h := hc (fun _ => x) (fun _ => 0) 0 (fun j => (hx j).trans_le (min_le_left _ _))
    rwa [robustCompressQ_raw,ite_eq_right hn,e] at h
  · intro h x r i hx
    rw [robustCompressQ_raw]
    split
    · subst n
      have e := Nat.div_lt_self hq (by decide : 1 < 2)
      simp [compressValue,Nat.div_eq_of_lt e]
    · rename_i hn
      exact (test _).mp (h.resolve_left hn _ (sum_le (x 0) (fun j =>
        lt_min (hx j) (x 0 j).isLt)))

/-- Register erasure gives the identical exact domain. -/
theorem compressQ_correct_iff (n k q d : ℕ) (hq : 0 < q) :
    CorrectCompression q d ((compressQ n k q d).toGadget (wordInterp k)) ↔
      Compress.Domain n k q d := by
  rw [← robustCompressQ_correct_iff n k q d hq]
  unfold CorrectCompression compressQ
  rw [PINIJoined.erased_output]
  rfl

/-- A sufficient bound depending only on the worst possible input sum. -/
theorem Compress.domain_of_error {n k q d : ℕ} (hq : 0 < q) (hd : d < k)
    (h : n*(q-1)*excess k q < half k d) : Compress.Domain n k q d := by
  refine Or.inr fun s hs => ?_
  rw [ite_eq_left hd,← readout_iff hq hd]
  exact accurate hq hd s ((Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right (min_le_left _ _) 1)))).trans_lt h)

/-- At the certified working width the output XOR reconstructs the rounded value. -/
theorem robustCompressQ_correct (n k q d : ℕ) (hq : 0 < q) (hk : Compress.width n q d ≤ k) :
    CorrectCompression q d ((robustCompressQ n k q d).toGadget (regInterp (wordInterp k))) :=
  (robustCompressQ_correct_iff _ _ _ _ hq).mpr
    (domain_of_error hq (precision hq hk).1 (precision hq hk).2)

/-- The ordinary program has the same certified working width. -/
theorem compressQ_correct (n k q d : ℕ) (hq : 0 < q) (hk : Compress.width n q d ≤ k) :
    CorrectCompression q d ((compressQ n k q d).toGadget (wordInterp k)) :=
  (compressQ_correct_iff _ _ _ _ hq).mpr
    (domain_of_error hq (precision hq hk).1 (precision hq hk).2)

/-- One conversion and one binary multiplication per row determine the four costs. -/
theorem robustCompressQ_cost (n k q d : ℕ) :
    let c := robustCompressQ n k q d
    c.size = prepGates n k q + csaGates n k + n ∧ c.regCount = csaRegs n k ∧
      c.randCount = csaWords n k ∧ c.depth regCost = csaDepth n k := by
  rw [robustCompressQ,Stage.indexedCircuit_eq]
  obtain ⟨x,y,z,e⟩ := (program n k q d).cost (by decide) (by rintro rfl; simp [prepGates,csaGates])
  refine ⟨x,y,z,e.trans ?_⟩
  split
  · subst n; rfl
  · rfl

/-- Erasure subtracts exactly the register count and preserves the whole tape. -/
theorem compressQ_cost (n k q d : ℕ) :
    let c := compressQ n k q d
    c.size = prepGates n k q + csaGates n k + n - csaRegs n k ∧
    c.randCount = csaWords n k := by
  obtain ⟨a,b⟩ := eraseRegisters_cost _ (robustCompressQ_valid n k q d).2.2
  obtain ⟨g,r,w,_⟩ := robustCompressQ_cost n k q d
  rw [g,r] at a
  exact ⟨Nat.eq_sub_of_add_eq a,b.trans w⟩

/-- At `k = width n q d` the local work grows at most linearly in `d`.
The carry-save part has the logarithmic width factor. -/
theorem compression_le (n k q d : ℕ) :
    let c := robustCompressQ n k q d
    c.size ≤ 66*n^2*(Nat.clog 2 k+1) + n*(2*k+1) + 2 ∧
    c.regCount ≤ 32*n^2*(Nat.clog 2 k+1) ∧ c.randCount ≤ 3*n^2*(Nat.clog 2 k+1) ∧
    c.depth regCost ≤ 4*(Nat.clog 2 n-1) + 2*Nat.clog 2 k + 4 ∧
    (compressQ n k q d).size ≤ c.size := by
  obtain ⟨g,r,w,e⟩ := robustCompressQ_cost n k q d
  obtain ⟨a,b,c,f⟩ := robustCsaA2B_cost n k
  obtain ⟨x,y,z⟩ := robustCsaA2B_le n k
  have u : factor k q ≤ 2^k := by
    have := Nat.div_le_self (2^k-1) q
    have : 0 < 2^k := by positivity
    unfold factor
    omega
  have v := Nat.log_mono_right (b := 2) u
  rw [Nat.log_pow (by decide)] at v
  have l := Nat.mul_le_mul_left n ((mulGates_le (factor k q)).trans (Nat.mul_le_mul_left 2 v))
  dsimp only
  rw [g,r,w,e,← a,← b,← c,← f,(compressQ_cost n k q d).1,← a]
  refine ⟨?_,y,z,robustCsaA2B_depth_le n k,Nat.sub_le _ _⟩
  rw [prepGates,Nat.mul_succ n (2*k)]
  split <;> omega

end Masking.PINIModQ
