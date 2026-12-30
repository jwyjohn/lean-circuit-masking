/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TreeSecurity
public import Masking.Explore.PINIJoined.SeedBounds
public import Masking.Explore.PINIJoined.TapeBounds
public import Masking.Explore.PINILimits.GateIntervals
public import Masking.Explore.PINIMixed.RobustCsaB2A
public import Masking.Explore.Refresh4.Main
public import Masking.LowerBounds.Refresh.ThreeShares

/-!
# Attainable random word bounds at full order

Here n counts the shares after the first one. Removing registers
retains the tape of each registered program.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINILimits PINIMixed

variable {n k : ℕ}

/-- Tighten the upper endpoint by taking another feasible cost. -/
theorem CostRange.include_cost {S : Set ℕ} {l u v : ℕ} (h : CostRange S l u)
    (hv : v ∈ S) : CostRange S l (min u v) := by
  rcases le_total u v with e|e
  · rwa [min_eq_left e]
  obtain ⟨_,a,ha,hl,_⟩ := h
  rw [min_eq_right e]
  exact ⟨hv,a,ha,hl,ha.2 hv⟩

/-- Choose the better of two attained counts. -/
theorem min_mem_cost {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : min a b ∈ S := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

/-- Include the erased carry-save circuit in the A2B endpoint. -/
def treeWordsA (n k : ℕ) := min (a2bUpper n k) (csaWords (n+1) k)

/-- Include both new mask circuits and the carry-save implementation. -/
def treeWordsB (n k : ℕ) := min (min (min (b2aUpper n k)
  (pairRecB2A (n+1) k).randCount) (strongPairB2A (n+1) k).randCount)
  (csaMaskWords (n+1) k)

/-- The two PINI tape intervals retain all exact small cases. -/
theorem tree_tapes (n k : ℕ) :
    WordInterval n k (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (treeWordsA n k) ∧
    WordInterval n k (wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (treeWordsB n k) := by
  refine ⟨CostRange.include_cost (joined_a2b_interval n k).1 ?_,
    CostRange.include_cost (CostRange.include_cost (CostRange.include_cost
      (joined_b2a_interval n k).1 ?_) ?_) ?_⟩
  · exact markedWords_subset _ _ ⟨_,(robustCsaA2B_valid _ _).1,robustCsaA2B_marks _ _,
      robustCsaA2B_implements _ _,robustCsaA2B_isRobustPINI _ _ n,(robustCsaA2B_cost _ _).2.2.1⟩
  · exact ⟨_,(pairRecB2A_valid _ _).1,pairRecB2A_implements _ _,pairRecB2A_isPINI _ _ n,rfl⟩
  · exact ⟨_,(strongPairB2A_valid _ _).1,strongPairB2A_implements _ _,strongPairB2A_isPINI _ _ n,rfl⟩
  exact markedWords_subset _ _ ⟨_,(robustCsaB2A_valid _ _).1,robustCsaB2A_marks _ _,
    robustCsaB2A_implements _ _,robustCsaB2A_isRobustPINI _ _ n,(robustCsaB2A_cost _ _).2.2.1⟩

/-- Tape counts of well-formed full-order SNI word conversions. -/
def strongWords (n k : ℕ) (I O : Encoding (n+1) (BitVec k)) : Set ℕ :=
  {w | ∃ c : UnaryCircuit n k, c.WellFormed ∧
    Implements (c.toGadget (wordInterp k)) I O (fun s => s) ∧
    IsSNI (c.toGadget (wordInterp k)) n ∧ c.randCount = w}

/-- At one bit either conversion is a Boolean refresh. -/
theorem bit_encodings (n : ℕ) : xorEncoding n 1 = addEncoding n (BitVec 1) := by
  apply congrArg Encoding.mk
  funext x
  change xorSum x = ∑ i, x i
  induction n with
  | zero => simp
  | succ n ih => rw [xorSum_succ,Fin.sum_univ_succ,xor_eq_add_of_le_one le_rfl,ih]

/-- Refresh costs at one bit, including both short ring programs. -/
def bitPrice (n : ℕ) : ℕ × ℕ :=
  if n = 2 then (4,2) else if n = 3 ∨ n = 4 then (2*(n+1),n+1)
  else ((n+1)*n,(n+1)*n/2)

/-- A single refresh realizes both one-bit endpoints. -/
theorem bit_price (n : ℕ) :
    ∃ c : UnaryCircuit n 1, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 1)) (xorEncoding (n+1) 1)
        (xorEncoding (n+1) 1) (fun s => s) ∧ IsSNI (c.toGadget (wordInterp 1)) n ∧
      c.size = (bitPrice n).1 ∧ c.randCount = (bitPrice n).2 := by
  have e : (fun s : Fin 1 → BitVec 1 => fun _ : Fin 1 => s 0) = fun s => s := by
    funext s i
    rw [Subsingleton.elim i 0]
  unfold bitPrice
  split
  next h =>
    subst n
    exact ⟨refreshThree 1,MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
      (refreshThree_buildOk 1),refreshThree_implements 1,refreshThree_isSNI 1,rfl,rfl⟩
  split
  next h =>
    rw [← e]
    rcases h with rfl|rfl
    · exact ⟨_,(ringRefresh_four_isSNIImpl 1).1,ringRefresh_four_implements 1,
        ringRefresh_four_isSNI 1,ringRefresh_four_size 1,rfl⟩
    exact ⟨_,(ringRefresh_five_isSNIImpl 1).1,ringRefresh_five_implements 1,
      ringRefresh_five_isSNI 1,ringRefresh_five_size 1,rfl⟩
  exact ⟨_,MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fullRefresh_buildOk (n+1) 1),
    fullRefresh_implements _ _,fullRefresh_isSNI _ _,fullRefresh_size _ _,rfl⟩

/-- Four shares on bits require the extra random bit in both directions. -/
theorem four_bit_tape :
    IsLeast (strongWords 3 1 (addEncoding 4 (BitVec 1)) (xorEncoding 4 1)) 4 ∧
    IsLeast (strongWords 3 1 (xorEncoding 4 1) (addEncoding 4 (BitVec 1))) 4 := by
  rw [← bit_encodings 4,and_self]
  obtain ⟨c,hw,hc,hs,_,hr⟩ := bit_price 3
  refine ⟨⟨c,hw,hc,hs,hr⟩,?_⟩
  rintro _ ⟨d,_,hd,h,rfl⟩
  refine isLeast_randCount_four_one.2 ⟨d,rfl,?_,h⟩
  intro x r i
  rw [Subsingleton.elim i 0]
  exact hd x r 0

/-- SNI word lower endpoint, including four shares on bits. -/
def strongLower (n k : ℕ) := if k = 0 then 0 else if k = 1 ∧ n = 3 then 4 else n

/-- Resolve wiring, bit refresh and two-share cases before comparing trees. -/
def strongUpper (n k w : ℕ) :=
  if k = 0 then 0 else if k = 1 then (bitPrice n).2 else if n = 1 then 1 else w

/-- The two strong A2B tape candidates. The balanced version has the same count. -/
def strongWordsA (n k : ℕ) := strongUpper n k
  (min (cgvA2B (n+1) k).randCount (strongPairA2B (n+1) k).randCount)

/-- The BCZ tape and the strong B2A tape with an interval child. -/
def strongWordsB (n k : ℕ) := strongUpper n k
  (min (bczRand (n+1)) (strongPairB2A (n+1) k).randCount)

private theorem zero_strong {I O : Encoding (n+1) (BitVec 0)}
    (h : 0 ∈ wordCosts n 0 I O) : 0 ∈ strongWords n 0 I O := by
  obtain ⟨c,hw,hc,_,hr⟩ := h
  refine ⟨c,hw,hc,?_,hr⟩
  intro P A _
  refine ⟨fun _ => ∅,fun _ => Nat.zero_le _,simulatable_of_pointwise ?_⟩
  intro x y _ _
  suffices x = y by rw [this]
  funext i j
  exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim

private theorem strong_mem (n k : ℕ) :
    strongWordsA n k ∈ strongWords n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) ∧
    strongWordsB n k ∈ strongWords n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)) := by
  unfold strongWordsA strongWordsB strongUpper
  split
  next h =>
    subst k
    exact ⟨zero_strong (markedWords_subset _ _ (marked_intervals n 0).1.1),
      zero_strong (markedWords_subset _ _ (marked_intervals n 0).2.1)⟩
  split
  next h =>
    subst k
    rw [← bit_encodings,and_self]
    obtain ⟨c,hw,hc,hs,_,hr⟩ := bit_price n
    exact ⟨c,hw,hc,hs,hr⟩
  split
  next h =>
    subst n
    obtain ⟨_,_,ha,hb⟩ := word_minima k
    rw [ite_eq_left (by omega : 1 ≤ k)] at ha hb
    obtain ⟨a,va,ea⟩ := ha.1
    obtain ⟨b,vb,eb⟩ := hb.1
    exact ⟨⟨a,va.1,va.2.1,va.2.2,ea⟩,b,vb.1,vb.2.1,vb.2.2,eb⟩
  constructor
  · obtain ⟨c,_,v,h⟩ := (Price.strongWithPair_family (n+1) k).witnesses.2
    exact ⟨c,v.wf,v.correct,h,v.rands⟩
  have l : (strongPairB2A (n+1) k).randCount ≤ (piniRecB2A (n+1) k).randCount :=
    ((strongPairB2A_savings (n+1) k).2 ▸ Nat.le_add_right _ _)
  rw [← min_eq_right l,← min_assoc]
  obtain ⟨c,_,v,h⟩ := (Price.directB_family (n+1) k).witnesses.2
  exact min_mem_cost ⟨c,v.wf,v.correct,h,v.rands⟩
    ⟨_,(strongPairB2A_valid _ _).1,strongPairB2A_implements _ _,strongPairB2A_isSNI _ _,rfl⟩

/-- Full-order SNI tape ranges, with one lower unit per share after the first
at positive widths and the exact four-share bit correction. -/
theorem strong_tree_tapes (n k : ℕ) :
    CostRange (strongWords n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (strongLower n k) (strongWordsA n k) ∧
    CostRange (strongWords n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (strongLower n k) (strongWordsB n k) := by
  obtain ⟨a,b⟩ := strong_mem n k
  refine ⟨CostRange.of_mem a ?_,CostRange.of_mem b ?_⟩
  all_goals
    intro w hw
    unfold strongLower
    split
    · exact Nat.zero_le _
    split
  · next h => obtain ⟨rfl,rfl⟩ := h; exact four_bit_tape.1.2 hw
  · obtain ⟨c,_,hc,hs,rfl⟩ := hw
    exact MixedPINI.le_randCount_of_isSNI_a2b (by omega) c hc hs
  · next h => obtain ⟨rfl,rfl⟩ := h; exact four_bit_tape.2.2 hw
  · obtain ⟨c,_,hc,hs,rfl⟩ := hw
    exact MixedPINI.le_randCount_of_isSNI_b2a (by omega) c hc hs

end Masking.PINIJoined
