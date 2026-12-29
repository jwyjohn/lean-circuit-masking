/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.A2B

/-!
# Uniform residue inputs

Sample canonical word tuples uniformly at a fixed value of the sum
decoder. For `0 < q ≤ 2 ^ k`, a bijection identifies these tuples with
additive sharings over `ZMod q`. The circuit samples independent full words.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits BCZ

variable {n k q : ℕ}

/-- Keep the low `k` bits of `a.val`. For `0 < q ≤ 2 ^ k` these bits represent the full residue. -/
def residueWord (k : ℕ) {q : ℕ} (a : ZMod q) : BitVec k := BitVec.ofNat k a.val

/-- The decoder agrees with the ring sum of the natural values. -/
theorem decode_eq_sum (q : ℕ) (x : Words n k) :
    (residueEncoding n k q).decode x = residueWord k (∑ i, ((x i).toNat : ZMod q)) := by
  rw [residueWord, ← Nat.cast_sum, ZMod.val_natCast]
  rfl

/-- Tuples below `q` whose decoded word equals the low `k` bits of the secret.
For `0 < q ≤ 2 ^ k` this is exactly the additive sharing law over `ZMod q`. -/
abbrev CanonicalSharing (n k : ℕ) {q : ℕ} (s : ZMod q) :=
  {x : Words n k // (∀ i, (x i).toNat < q) ∧ (residueEncoding n k q).decode x = residueWord k s}

variable [NeZero q]

/-- The embedding preserves the value when the word space contains all residues. -/
theorem residueWord_toNat (hk : q ≤ 2 ^ k) (a : ZMod q) : (residueWord k a).toNat = a.val :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (a.val_lt.trans_le hk))

/-- Each uniformly sampled ring sharing gives one uniformly sampled canonical word tuple. -/
def canonicalEquiv (n : ℕ) (hk : q ≤ 2 ^ k) (s : ZMod q) :
    (addEncoding n (ZMod q)).Sharing s ≃ CanonicalSharing n k s where
  toFun x := ⟨fun j => residueWord k (x.val j), fun j =>
    (residueWord_toNat hk _).trans_lt (x.val j).val_lt, by
      rw [decode_eq_sum]
      simp only [residueWord_toNat hk, ZMod.natCast_zmod_val]
      exact congrArg (residueWord k) x.property⟩
  invFun x := ⟨fun j => ((x.val j).toNat : ZMod q), by
    have h := x.property.2
    rw [decode_eq_sum] at h
    have e := congrArg BitVec.toNat h
    rw [residueWord_toNat hk, residueWord_toNat hk] at e
    simpa only [addEncoding, ZMod.natCast_zmod_val] using congrArg (fun m : ℕ => (m : ZMod q)) e⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact (congrArg (fun m : ℕ => (m : ZMod q)) (residueWord_toNat hk (x.val i))).trans
      (ZMod.natCast_zmod_val _)
  right_inv x := by
    apply Subtype.ext
    funext i
    apply BitVec.eq_of_toNat_eq
    exact (residueWord_toNat hk ((x.val i).toNat : ZMod q)).trans
      (ZMod.val_cast_of_lt (x.property.1 i))

/-- Every residue has at least one canonical sharing for a positive share count. -/
theorem canonical_nonempty (n : ℕ) (hk : q ≤ 2 ^ k) (s : ZMod q) :
    Nonempty (CanonicalSharing (n + 1) k s) := by
  obtain ⟨x, hx⟩ := addEncoding_isSurjective n (ZMod q) s
  exact ⟨canonicalEquiv (n + 1) hk s ⟨x, hx⟩⟩

private theorem reindex {A B C D V : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq V] (e : A ≃ B) (d : C ≃ D) {f : B → V} {g : D → V}
    (h : SameDist (f ∘ e) (g ∘ d)) : SameDist f g := by
  intro v
  specialize h v
  rw [count_comp_equiv, count_comp_equiv, Fintype.card_congr e, Fintype.card_congr d] at h
  exact h

/-- Any `n` positions in a canonical sharing of length `n + 1` have a law
independent of the residue. -/
theorem canonical_private (n : ℕ) (hk : q ≤ 2 ^ k) (T : Finset (Fin (n + 1)))
    (hT : T.card ≤ n) (s s' : ZMod q) :
    SameDist (fun x : CanonicalSharing (n + 1) k s => T.restrict x.val)
      (fun x : CanonicalSharing (n + 1) k s' => T.restrict x.val) := by
  apply reindex (canonicalEquiv _ hk s) (canonicalEquiv _ hk s')
  exact (addEncoding_isPrivate n (ZMod q) T hT s s').comp
    (fun x i => residueWord k (x i))

/-- Probing security on the range-restricted fibres of the word decoder.
The tape space is the full declared word space. -/
def IsResidueProbingSecure (q : ℕ) [NeZero q]
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (t : ℕ) : Prop :=
  ∀ (P : Finset (Option (Wire c.inputCount c.size))), P.card ≤ t → ∀ s s' : Fin 1 → ZMod q,
    SameDist
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s i)) × Words c.randCount k =>
        (c.toGadget (wordInterp k)).obs P (fun i => (p.1 i).val) p.2)
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s' i)) × Words c.randCount k =>
        (c.toGadget (wordInterp k)).obs P (fun i => (p.1 i).val) p.2)

/-- At `0 < q ≤ 2 ^ k`, order-`n` NI suffices on `n + 1` shares with uniform canonical inputs. -/
theorem probing_of_isNI (hk : q ≤ 2 ^ k)
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1)}
    (h : IsNI (c.toGadget (wordInterp k)) n) : IsResidueProbingSecure q c n := by
  intro P hp s s'
  let e (a : Fin 1 → ZMod q) :=
    (Equiv.piCongrRight fun i => canonicalEquiv (n + 1) hk (a i)).prodCongr
      (Equiv.refl (Words c.randCount k))
  apply reindex (e s) (e s')
  exact h.sameDist_embedded (addEncoding_isPrivate n (ZMod q)) (residueWord k) P hp s s'

/-- For uniform canonical word sharings, `n + 1` shares protect against `n` probes.
Security needs only enough space to represent every residue. -/
theorem a2bQ_isProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k) :
    IsResidueProbingSecure q (a2bQ (n + 1) k q) n :=
  probing_of_isNI hk (a2bQ_isSNI (n + 1) k q).isNI

end Masking.PINIModQ
