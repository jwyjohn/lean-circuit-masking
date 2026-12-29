/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.WordPrivacy
import Masking.Explore.PINIConv.RecMerge
import Masking.Explore.New.Randomness
import Masking.LowerBounds.AndCount.Words

/-! # Canonical samples and the range of the full word privacy criterion -/

open Masking Masking.PINIModQ Masking.BCZ

namespace MaskingTest.Review.P5

example : residueWord 2 (4 : ZMod 5) = residueWord 2 (0 : ZMod 5) := by decide

example : Nonempty (CanonicalSharing 1 2 (4 : ZMod 5)) :=
  ⟨⟨fun _ => 0, fun _ => (by decide : (0 : BitVec 2).toNat < 5), by decide⟩⟩

/-- Every canonical sample space at positive share count has the same size. -/
theorem canonical_card {k q : ℕ} [NeZero q] (n : ℕ) (hk : q ≤ 2 ^ k) (s : ZMod q) :
    Fintype.card (CanonicalSharing (n + 1) k s) = q ^ n := by
  rw [← Fintype.card_congr (canonicalEquiv (n + 1) hk s),
    Fintype.card_congr (addSharingEquiv n s), Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Above every possible unreduced sum the decoder is ordinary word addition. -/
theorem wide_modulus (n k q : ℕ) (h : n * (2 ^ k - 1) < q) :
    residueEncoding n k q = addEncoding n (BitVec k) := by
  apply congrArg Encoding.mk
  funext x
  have upper : (∑ i, (x i).toNat) ≤ ∑ _ : Fin n, (2 ^ k - 1) :=
    Finset.sum_le_sum fun i _ => by have := (x i).isLt; omega
  have lt : (∑ i, (x i).toNat) < q := lt_of_le_of_lt (by simpa using upper) h
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, toNat_sum_words]

example : ¬ 7 ∣ 2 ^ 2 ∧ (residueEncoding 2 2 7).IsPrivate 1 ∧
    IsProbingSecure ((a2bQ 2 2 7).toGadget (wordInterp 2)) (residueEncoding 2 2 7) 1 := by
  rw [wide_modulus 2 2 7 (by decide)]
  have h := addEncoding_isPrivate 1 (BitVec 2)
  exact ⟨by decide, h, (a2bQ_isSNI 2 2 7).isProbingSecure h⟩

private def counts (s : BitVec 3) (valid : Bool) : ℕ × ℕ :=
  let fibre := (Finset.univ : Finset (Fin 2 → BitVec 3)).filter fun x =>
    (residueEncoding 2 3 3).decode x = s ∧ (valid → ∀ i, (x i).toNat < 3)
  (fibre.card, (fibre.filter fun x => x 0 = 0).card)

#guard [0, 1, 2].map (fun s => counts s false) == [(21, 3), (22, 3), (21, 2)]
#guard [0, 1, 2].all fun s => counts s true == (3, 1)

example {k n r g : ℕ} {body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
    {F : Words n k → BitVec k → Prop} (h : Certified body g F) (hn : 0 < n) :
    IsSNI ((MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)) (n - 1) := by
  obtain ⟨_, _, _, _, hu, vu, et, ht, _, ly, _, sim⟩ := h
  exact PINIConv.Rec.strong_top hn body et ly hu vu ht sim

end MaskingTest.Review.P5
