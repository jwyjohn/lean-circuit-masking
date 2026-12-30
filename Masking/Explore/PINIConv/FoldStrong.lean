/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FoldRows

/-!
# Strong non-interference of the balanced refresh

For two inputs that agree on the probe labels, change one free entry of
the second input to make the totals equal. The coupling of the interval
construction then matches all outputs. Restoring that entry leaves the
requested positions and probes unchanged.
-/

@[expose] public section

namespace Masking.PINIConv

namespace FoldTree

open PINIMixed.Pipeline
open Recombine (fresh matrix)

variable {m k : ℕ}

/-- The output mask sums cancel. -/
theorem correct (hm : 0 < m) (k : ℕ) :
    Implements ((circuit m k).toGadget (wordInterp k)) (xorEncoding (m+1) k)
      (xorEncoding (m+1) k) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  exact (congrArg xorSum (output hm x r)).trans (Recombine.total _ _)

/-- Internal requests cost one index each. Output positions cost none. -/
theorem secure (hm : 0 < m) (k : ℕ) :
    IsSNI ((circuit m k).toGadget (wordInterp k)) m := by
  intro P O h
  choose index label using labels hm k
  let S := P.image index
  let T := O.image Prod.snd
  have hs : S.card ≤ P.card := Finset.card_image_le
  have ht : T.card ≤ O.card := Finset.card_image_le
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S ∪ T).card < (Finset.univ : Finset (Fin (m+1))).card by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (Finset.card_union_le _ _) (by omega))
  refine ⟨fun _ => S,fun _ => hs,fun x y hxy => ?_⟩
  let z := fun i => y 0 i ^^^ (if i = p then xorSum (x 0) ^^^ xorSum (y 0) else 0)
  have eq (i) (hi : i ∈ S ∪ T) : z i = y 0 i := by
    have ne : i ≠ p := fun h => hp (h ▸ hi)
    simp [z,ne]
  have hz : xorSum (x 0) = xorSum z := by
    unfold z
    rw [xorSum_xor,ISW.xorSum_single,BitVec.xor_comm (xorSum (x 0))]
    rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  obtain ⟨e,he⟩ := Recombine.couple S (by omega) True (x 0) z
    (fun i hi => (hxy 0 i hi).trans (eq i (Finset.mem_union_left _ hi)).symm) (fun _ => hz)
  apply sameDist_of_equiv e
  intro r
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · have hi : index w ∈ S := Finset.mem_image_of_mem _ hw
    exact (label w x y r (e r) (hxy 0 _ hi) ((he r).1 _ hi)).symm
  obtain ⟨⟨l,j⟩,hj,hw⟩ := Finset.mem_image.mp hw
  rw [Subsingleton.elim l 0] at hw
  simp only [Gadget.obs,← hw]
  have ht' : j ∈ T := Finset.mem_image_of_mem Prod.snd hj
  have q := congrFun ((he r).2 trivial) j
  rw [fresh,fresh,eq j (Finset.mem_union_right _ ht')] at q
  exact ((congrFun (output hm y (e r)) j).trans q.symm).trans
    (congrFun (output hm x r) j).symm

end FoldTree

open FoldTree

/-- The interval tree followed by a balanced fold of the incident masks in each output row. -/
def balancedPairA2B (n k : ℕ) : Rec.Circuit n k :=
  match n with
  | 0 => pairRecA2B 0 k
  | 1 => pairRecA2B 1 k
  | m+2 => seqCircuit (circuit (m+1) k) (pairRecA2B (m+2) k) (pairRecA2B_valid _ _).1

/-- The balanced final refresh preserves decoding on every tape. -/
theorem balancedPairA2B_implements (n k : ℕ) :
    Implements ((balancedPairA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) := by
  match n with
  | 0 | 1 => exact pairRecA2B_implements _ _
  | m+2 =>
    rw [balancedPairA2B]
    exact seqCircuit_implements (wordInterp k)
      (correct (Nat.succ_pos m) k) (pairRecA2B_implements _ _)

/-- The conversion is strongly non-interfering at the full order. -/
theorem balancedPairA2B_isSNI (n k : ℕ) :
    IsSNI ((balancedPairA2B n k).toGadget (wordInterp k)) (n-1) := by
  match n with
  | 0 | 1 => exact isSNI_zero _
  | m+2 =>
    rw [balancedPairA2B]
    exact seqCircuit_isSNI_of_refresh_after (wordInterp k)
      (readsRands_build _ _ _ _ _ _) (secure (Nat.succ_pos m) k) (pairRecA2B_isPINI _ _ _).isNI

/-- The conversion is probe isolating at every order. -/
theorem balancedPairA2B_isPINI (n k t : ℕ) :
    IsPINI ((balancedPairA2B n k).toGadget (wordInterp k)) t :=
  (balancedPairA2B_isSNI n k).isPINI_each_order t

/-- The balanced rows preserve both exact counts of the strong interval tree. -/
theorem balancedPairA2B_cost (n k : ℕ) :
    (balancedPairA2B n k).size = (strongPairA2B n k).size ∧
    (balancedPairA2B n k).randCount = (strongPairA2B n k).randCount := by
  rw [strongPairA2B,thenRefresh_size,thenRefresh_randCount]
  match n with
  | 0 | 1 => exact ⟨rfl,rfl⟩
  | m+2 =>
    rw [balancedPairA2B,seqCircuit_size,(valid (Nat.succ_pos m) k).2]
    exact ⟨rfl,rfl⟩

end Masking.PINIConv
