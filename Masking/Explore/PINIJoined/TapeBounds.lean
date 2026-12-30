/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SmallGates
public import Masking.Explore.PINIJoined.RegisteredPaths
public import Masking.Explore.PINILimits.DirectWords
public import Masking.Explore.PINILimits.Blocks
public import Masking.Explore.PINILimits.Condition
public import Masking.Explore.PINILimits.OverflowProof
public import Masking.Explore.PINILimits.CarryProof
public import Masking.Explore.PINILimits.Cycle
public import Masking.Explore.PINIMixed.TableRandom
public import Masking.Explore.PINIMixed.MaskDirect
public import Masking.Explore.PINIModQ.Minimum
import Mathlib.Tactic.IntervalCases

/-!
# Full-order random word intervals

The parameter n counts shares beyond the first. Both models include
arbitrary well-formed layouts. The register model requires the explicit
program marks. Erasure preserves the random word count.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINILimits PINIMixed Pipeline PINIModQ

variable {n k t m : ℕ}

/-- Two tape words per pair per round strictly improve the direct endpoint. -/
theorem pair_a2b_interval (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n - n / k ≤ m ∧ m ≤ 2 * ksRounds k * Direct.pairCount (n+1) ∧
      2 * ksRounds k * Direct.pairCount (n+1) < directA (n+1) k :=
  two_per_pair_interval hn hk (pairRecA2B (n+1) k) (pairRecA2B_valid _ _).1
    (pairRecA2B_implements _ _) (pairRecA2B_isPINI _ _ _) (pairRecA2B_cost _ _).2

/-- Attainable tape lengths of marked register circuits at full order. -/
def markedWords (n k : ℕ) (I O : Encoding (n+1) (BitVec k)) : Set ℕ :=
  {w | ∃ c : RegisteredConversion (n+1) k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
    Implements (c.toGadget (regInterp (wordInterp k))) I O (fun s => s) ∧
    IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt n ∧ c.randCount = w}

/-- Erasure embeds the attainable tape lengths into the ordinary cost set. -/
theorem markedWords_subset (I O : Encoding (n+1) (BitVec k)) :
    markedWords n k I O ⊆ wordCosts n k I O := by
  rintro _ ⟨c,hw,_,hc,hp,rfl⟩
  exact ⟨eraseRegisters c,fun i j => by simp [eraseRegisters,hw i j],
    eraseRegisters_implements hc,eraseRegisters_isPINI hp,rfl⟩

/-- The positive-order bit bound and every admissible block bound hold
for robust PINI in the two directions, even without a layout hypothesis. -/
theorem registered_word_lower (ht : 1 ≤ t) (hn : t < n) (hk : 2 ≤ k)
    (c : RegisteredConversion n k)
    (hp : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    let G := c.toGadget (regInterp (wordInterp k))
    let B := Implements G (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s)
    let A := Implements G (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s)
    (B → k + t - 2 ≤ k * c.randCount) ∧ (A → t ≤ k * c.randCount) ∧
    (B ∨ A → ∀ m, (m+1)*(n-t) ≤ n → m - m/k ≤ c.randCount) := by
  have h := eraseRegisters_isPINI hp
  exact ⟨fun e => bits_le_randCount_of_isPINI_b2a ht hn hk _ (eraseRegisters_implements e) h,
    fun e => bits_le_randCount_of_isPINI_a2b ht hn hk _ (eraseRegisters_implements e) h,
    fun e _ hm => blocks_le_randCount_of_isPINI hn hm (by omega) _
      (e.imp (fun v => eraseRegisters_implements v) (fun v => eraseRegisters_implements v)) h⟩

/-- Rounded information bound for n additional shares. -/
def wordLower (n k : ℕ) := if k = 0 then 0 else n - n/k

/-- The upper endpoint has a witness. The lower endpoint applies to the minimum. -/
def WordInterval (n k : ℕ) (S : Set ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ ∃ m, IsLeast S m ∧ wordLower n k ≤ m ∧ m ≤ u

private theorem bounded {S : Set ℕ} {I O : Encoding (n+1) (BitVec k)} {u : ℕ}
    (h : S ⊆ wordCosts n k I O) (e : u ∈ S)
    (hd : (I = xorEncoding (n+1) k ∧ O = addEncoding (n+1) (BitVec k)) ∨
      (I = addEncoding (n+1) (BitVec k) ∧ O = xorEncoding (n+1) k)) :
    WordInterval n k S u := by
  classical
  have he : ∃ w, w ∈ S := ⟨_,e⟩
  refine ⟨e,Nat.find he,⟨Nat.find_spec he,fun _ v => Nat.find_min' he v⟩,?_,Nat.find_min' he e⟩
  unfold wordLower
  split
  · exact Nat.zero_le _
  obtain ⟨c,_,hc,hp,hw⟩ := h (Nat.find_spec he)
  rw [← hw]
  apply blocks_le_randCount_of_isPINI (Nat.lt_succ_self n) (by simp) (by omega) c _ hp
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl hc
  · exact .inr hc

private theorem narrow (hk : k ≤ 1) (n : ℕ) :
    xorEncoding n k = addEncoding n (BitVec k) := by
  apply congrArg Encoding.mk
  funext x
  change xorSum x = ∑ i, x i
  induction n with
  | zero => simp
  | succ n ih => rw [xorSum_succ,Fin.sum_univ_succ,xor_eq_add_of_le_one hk,ih]

private theorem zeroTape (I : Encoding (n+1) (BitVec k)) : 0 ∈ markedWords n k I I := by
  let F := (Box.delay (n+1) k (0 : Fin 1) 0).stage
  refine ⟨F.circuit,F.valid.1,rfl,?_,F.secure n,rfl⟩
  intro x r i
  rw [Subsingleton.elim i 0]
  exact congrArg I.decode (F.output x r 0)

/-- Use direct wiring at small widths and the one-word circuit at two shares. -/
def markedUpper (n k w : ℕ) := if k ≤ 1 then 0 else if n = 1 then 1 else w

/-- Both marked intervals include the one-word specialization and the
recursive register circuits. The proof covers a single share and width zero. -/
theorem marked_intervals (n k : ℕ) :
    WordInterval n k (markedWords n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (markedUpper n k (robustRecA2B (n+1) k).randCount) ∧
    WordInterval n k (markedWords n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (markedUpper n k (robustRecB2A (n+1) k).randCount) := by
  refine ⟨bounded (markedWords_subset _ _) ?_ (.inr ⟨rfl,rfl⟩),
    bounded (markedWords_subset _ _) ?_ (.inl ⟨rfl,rfl⟩)⟩
  · unfold markedUpper
    split
    next h => rw [narrow h]; exact zeroTape _
    next h =>
      split
      next e =>
        subst n
        have e := (isLeast_randCount_isRobustPINI_a2b k 1 le_rfl).1
        rw [ite_eq_right h] at e
        exact e
      exact ⟨_,(robustRecA2B_valid _ _).1,robustRecA2B_marks _ _,robustRecA2B_implements _ _,
        robustRecA2B_isRobustPINI _ _ _,rfl⟩
  · unfold markedUpper
    split
    next h => rw [narrow h]; exact zeroTape _
    next h =>
      split
      next e =>
        subst n
        have e := (isLeast_randCount_isRobustPINI_b2a k 1 le_rfl).1
        rw [ite_eq_right h] at e
        exact e
      exact ⟨_,(robustRecB2A_valid _ _).1,robustRecB2A_marks _ _,robustRecB2A_implements _ _,
        robustRecB2A_isRobustPINI _ _ _,rfl⟩

/-- Add the exact three-share cycles to the full-order word endpoints. -/
def cycleUpper (n k w : ℕ) :=
  if n = 2 ∧ 2 ≤ k ∧ k ≤ 4 then n - n/k else w

/-- Tape endpoint from both tree families and the width-specific witnesses. -/
def a2bUpper (n k : ℕ) := cycleUpper n k
  (min (markedUpper n k (robustRecA2B (n+1) k).randCount)
    (min (cgvA2B (n+1) k).randCount (pairRecA2B (n+1) k).randCount))

/-- Tape endpoint including the erased registered mask conversion. -/
def b2aUpper (n k : ℕ) := cycleUpper n k
  (min (markedUpper n k (robustRecB2A (n+1) k).randCount)
    (min (bczRand (n+1)) (piniRecB2A (n+1) k).randCount))

private theorem combine {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : min a b ∈ S := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The ordinary A2B interval includes the strong pair tree. Its extra
refresh costs one word per pair at the root. -/
theorem joined_a2b_interval (n k : ℕ) :
    WordInterval n k (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (a2bUpper n k) ∧ a2bUpper n k ≤ (strongPairA2B (n+1) k).randCount ∧
    ∀ c : Rec.Circuit (n+1) k, Price.WithPair c → a2bUpper n k ≤ c.randCount := by
  have a := (Price.withPair_family (n+1) k).minima.2
  have le : a2bUpper n k ≤ min (cgvA2B (n+1) k).randCount (pairRecA2B (n+1) k).randCount := by
    unfold a2bUpper cycleUpper
    split
    next h =>
      obtain ⟨rfl,hl,hu⟩ := h
      have j := pair_a2b_interval (n := 2) le_rfl hl
      obtain ⟨_,_,l,u,s⟩ := j
      rw [(pairRecA2B_cost _ _).2]
      unfold directA a2bWords at s
      omega
    exact min_le_right _ _
  refine ⟨bounded (Set.Subset.refl _) ?_ (.inr ⟨rfl,rfl⟩),le.trans ?_,
    fun c h => le.trans (a.2 ⟨c,h,rfl⟩)⟩
  · unfold a2bUpper cycleUpper
    split
    next h =>
      obtain ⟨rfl,hl,hu⟩ := h
      interval_cases k
      · exact isLeast_randCount_isPINI_a2b_three_two.1
      · exact isLeast_randCount_isPINI_a2b_three_three.1
      · exact isLeast_randCount_isPINI_a2b_three_four.1
    apply combine (markedWords_subset _ _ (marked_intervals n k).1.1)
    obtain ⟨c,hc,hw⟩ := a.1
    have h := (Price.withPair_family _ _).valid hc
    exact ⟨c,h.wf,h.correct,h.pini n,hw⟩
  · apply (min_le_right _ _).trans
    rw [(pairRecA2B_cost _ _).2,(strongPairA2B_cost _ _).2]
    exact Nat.le_add_right _ _

/-- The ordinary B2A interval compares all six direct input choices with
the marked upper bound after erasure and the short cycles. -/
theorem joined_b2a_interval (n k : ℕ) :
    WordInterval n k (wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (b2aUpper n k) ∧
    ∀ c : Rec.Circuit (n+1) k, Price.DirectB c → b2aUpper n k ≤ c.randCount := by
  have a := (Price.directB_family (n+1) k).minima.2
  refine ⟨bounded (Set.Subset.refl _) ?_ (.inl ⟨rfl,rfl⟩),?_⟩
  · unfold b2aUpper cycleUpper
    split
    next h =>
      obtain ⟨rfl,hl,hu⟩ := h
      interval_cases k
      · exact isLeast_randCount_isPINI_b2a_three_two.1
      · exact isLeast_randCount_isPINI_b2a_three_three.1
      · exact isLeast_randCount_isPINI_b2a_three_four.1
    apply combine (markedWords_subset _ _ (marked_intervals n k).2.1)
    obtain ⟨c,hc,hw⟩ := a.1
    have h := (Price.directB_family _ _).valid hc
    exact ⟨c,h.wf,h.correct,h.pini n,hw⟩
  intro c hc
  unfold b2aUpper cycleUpper
  split
  next h =>
    have e := (Price.directB_family _ _).valid hc
    exact (word_rounding (by omega : 1 ≤ k) _ _).mp
      (mul_le_randCount_of_isPINI_b2a c e.correct (e.pini n))
  exact (min_le_right _ _).trans (a.2 ⟨c,hc,rfl⟩)

/-- The two residue tape minima differ from the word minimum exactly
when the width admits a carry and the residue alphabet has at most two elements. -/
theorem residue_word_minima (k q : ℕ) (hq : 0 < q) (hw : q ≤ 2^k) :
    let w := if 2 ≤ k then 1 else 0
    let v := if q ≤ 2 then 0 else 1
    LeastWords (IsPINIA2B (k := k)) w ∧
    IsLeast {r | ∃ c : Rec.Circuit 2 k, c.WellFormed ∧
      CorrectA2BQ q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) 1 ∧
      c.randCount = r} v ∧
    IsLeast {r | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      CorrectA2BQ q (c.toGadget (regInterp (wordInterp k))) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt 1 ∧ c.randCount = r} v ∧
    v ≤ w ∧ (v ≠ w ↔ 2 ≤ k ∧ q ≤ 2) := by
  refine ⟨(word_minima k).1,isLeast_randCount_isPINI_a2bQ k q 1 hq hw le_rfl,
    isLeast_randCount_isRobustPINI_a2bQ k q 1 hq hw le_rfl,?_⟩
  by_cases h : 2 ≤ k
  · by_cases l : q ≤ 2 <;> simp [h,l]
  have l : q ≤ 2 := hw.trans (Nat.pow_le_pow_right (by decide) (show k ≤ 1 by omega))
  simp [h,l]

end Masking.PINIJoined
