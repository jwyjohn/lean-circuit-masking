/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight

/-!
# Eight tapes for A2B at order two

The first output carries the difference between the sum and the XOR.
Three random bits hide the difference from this output together with
any other one output. The gadget exposes only output wires.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Eight

/-- The word type of the construction and its tape. -/
abbrev B := BitVec 3

/-- Four even masks with zero XOR. -/
def masks (r : B) : Fin 4 → B :=
  let x := if r.getLsbD 0 then (2 : B) else 0
  let y := if r.getLsbD 1 then (4 : B) else 0
  let z := r.getLsbD 2
  ![x ^^^ y, if z then 6 else 0, x ^^^ (if z then 2 else 0), y ^^^ (if z then 4 else 0)]

/-- Place the decoder correction in the first mask. -/
def four (e r : B) : Fin 4 → B :=
  Function.update (masks r) 0 (masks r 0 ^^^ e)

private theorem decode : ∀ e r, xorSum (four e r) = e := by decide +kernel

private theorem hide : ∀ (i : Fin 4) (e d : B), par e = false → par d = false →
    ∃ s : B, ∀ r, four d (r ^^^ s) 0 = four e r 0 ∧ four d (r ^^^ s) i = four e r i := by
  decide +kernel

/-- Extend the four masks by zero at every further position. -/
def correction (n : ℕ) (e r : BitVec 3) : Fin (n+4) → BitVec 3 :=
  fun i => if h : i.val < 4 then four e r ⟨i.val, h⟩ else 0

/-- The padded masks share the correction. -/
theorem correction_xor (n : ℕ) (e r : BitVec 3) : xorSum (correction n e r) = e := by
  induction n with
  | zero =>
    have he : correction 0 e r = four e r :=
      funext fun i => by simp [correction, show i.val < 4 from i.isLt]
    rw [he, decode]
  | succ n ih =>
    rw [xorSum_castSucc]
    have he : (fun j : Fin (n+4) => correction (n+1) e r j.castSucc) = correction n e r := rfl
    rw [he, ih]
    simp [correction, Fin.last, show ¬ n + 4 < 4 by omega]

/-- A permutation matches the masked corrections at up to two indices. -/
theorem match_pair {n : ℕ} (S : Finset (Fin (n+4))) (h : S.card ≤ 2)
    (e d : BitVec 3) (he : par e = false) (hd : par d = false) :
    ∃ E : BitVec 3 ≃ BitVec 3, ∀ r, ∀ i ∈ S, correction n d (E r) i = correction n e r i := by
  by_cases hz : 0 ∈ S
  · have hs : (S.erase 0).card ≤ 1 := by rw [Finset.card_erase_of_mem hz]; omega
    obtain ⟨j, hj⟩ : ∃ j, ∀ i ∈ S, i = 0 ∨ i = j := by
      by_cases h' : (S.erase 0).Nonempty
      · obtain ⟨j, hj⟩ := h'
        exact ⟨j, fun i hi => or_iff_not_imp_left.mpr fun hn =>
          Finset.card_le_one.mp hs _ (Finset.mem_erase.mpr ⟨hn,hi⟩) _ hj⟩
      · exact ⟨0, fun i hi => or_iff_not_imp_left.mpr fun hn =>
          (h' ⟨i,Finset.mem_erase.mpr ⟨hn,hi⟩⟩).elim⟩
    let q : Fin 4 := if h : j.val < 4 then ⟨j.val,h⟩ else 0
    obtain ⟨s, hs⟩ := hide q e d he hd
    let E : B ≃ B := ⟨(· ^^^ s), (· ^^^ s), by intro r; simp [BitVec.xor_assoc],
      by intro r; simp [BitVec.xor_assoc]⟩
    refine ⟨E, fun r i hi => ?_⟩
    rcases hj i hi with rfl | rfl
    · exact (hs r).1
    · by_cases hb : i.val < 4
      · simpa only [q, hb, ↓reduceDIte, correction, E, Equiv.coe_fn_mk] using (hs r).2
      · simp [correction, hb]
  · refine ⟨Equiv.refl _, fun r i hi => ?_⟩
    have hn : i.val ≠ 0 := fun h => hz ((Fin.ext h : i = 0) ▸ hi)
    unfold correction
    split
    · rename_i ht
      have ht' : (⟨i.val,ht⟩ : Fin 4) ≠ 0 := fun h => hn (congrArg Fin.val h)
      simp [four, ht']
    · rfl

end Eight

/-- A width-three A2B on at least four shares. Its tape is one three-bit word. -/
def eightA2B (n : ℕ) :
    Gadget (Fin 1) (Fin 1) (n+4) (n+4) (BitVec 3) (BitVec 3) (Fin (n+4)) where
  wire i x r := x 0 i ^^^ Eight.correction n (wordSum _ _ (x 0) ^^^ xorSum (x 0)) r i
  out _ i := i

/-- The four corrections have XOR equal to the change in the decoder. -/
theorem eightA2B_implements (n : ℕ) : Implements (eightA2B n)
    (addEncoding (n+4) (BitVec 3)) (xorEncoding (n+4) 3) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  change xorSum (fun j => x 0 j ^^^ Eight.correction n (wordSum _ _ (x 0) ^^^ xorSum (x 0)) r j)
    = wordSum _ _ (x 0)
  rw [xorSum_xor, Eight.correction_xor, BitVec.xor_comm (wordSum ..)]
  simp [← BitVec.xor_assoc]

/-- Any two observations can use their own input indices. -/
theorem eightA2B_isPINI (n : ℕ) : IsPINI (eightA2B n) 2 := by
  intro P A h
  refine ⟨P, le_rfl, ?_⟩
  have ho : (eightA2B n).outWiresAt A = A := by
    ext i
    simp [Gadget.outWiresAt, Gadget.outWires, eightA2B]
  rw [ho, Finset.union_comm A P]
  intro x y hxy
  obtain ⟨E,he⟩ := Eight.match_pair (P ∪ A) ((Finset.card_union_le _ _).trans h) _ _
    (par_wordSum_xor_xorSum (x 0)) (par_wordSum_xor_xorSum (y 0))
  refine sameDist_of_equiv E fun r => funext fun i => ?_
  exact congrArg₂ (· ^^^ ·) (hxy 0 i.val i.property).symm (he r i.val i.property)

end Masking.PINILimits
