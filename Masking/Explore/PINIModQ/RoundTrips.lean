/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResidueTape
public import Masking.Explore.PINIModQ.RecA2B

/-!
# Round trips through the residue and Boolean encodings

The two stages have independent tapes. The Boolean round trip preserves
canonical secrets. On canonical inputs the arithmetic round trip
preserves the decoded word and returns canonical shares. For `q ≤ 2^k`
this also preserves the sum modulo `q`.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ PINIConv

variable {n k q : ℕ} {R S W V : Type*}

/-- Probing on canonical word inputs with an arbitrary finite tape. -/
def CanonicalProbing (q : ℕ) [NeZero q] [Fintype R]
    (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : Fin 1 → ZMod q,
    SameDist
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s i)) × R =>
        G.obs P (fun i => (p.1 i).val) p.2)
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s' i)) × R =>
        G.obs P (fun i => (p.1 i).val) p.2)

/-- The gadget form specializes to the word circuit experiment. -/
theorem canonicalProbing_iff (q : ℕ) [NeZero q] (c : Rec.Circuit n k) (t : ℕ) :
    CanonicalProbing q (c.toGadget (wordInterp k)) t ↔ IsResidueProbingSecure q c t := Iff.rfl

private theorem canonicalProbing [NeZero q] [Fintype R] [DecidableEq W] (hw : q ≤ 2 ^ k)
    {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (h : IsNI G n) : CanonicalProbing q G n := by
  intro P hP s s' v
  let e (u : Fin 1 → ZMod q) :=
    (Equiv.piCongrRight fun i => canonicalEquiv (n + 1) hw (u i)).prodCongr (Equiv.refl R)
  rw [← count_comp_equiv (e s), ← count_comp_equiv (e s'),
    ← Fintype.card_congr (e s), ← Fintype.card_congr (e s')]
  exact h.sameDist_embedded (addEncoding_isPrivate n (ZMod q)) (residueWord k) P hP s s' v

variable [NeZero q] [Fintype R] [Fintype S] [DecidableEq W] [DecidableEq V]

/-- Guarantees for the Boolean round trip `U` and the arithmetic round trip `D`. -/
structure RoundTrips (q : ℕ) [NeZero q] (U : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W)
    (D : Gadget (Fin 1) (Fin 1) n n (BitVec k) S V) : Prop where
  /-- The XOR decoder returns each canonical secret on every tape. -/
  boolean : ∀ x r i, (xorSum (x 0)).toNat < q → xorSum (U.output x r i) = xorSum (x 0)
  /-- Canonical inputs give canonical outputs with the same decoded word.
  For `q ≤ 2^k` their sums agree modulo `q`. -/
  arithmetic : ∀ x r i, ResidueShares q (x 0) → ResidueShares q (D.output x r i) ∧
    (residueEncoding n k q).decode (D.output x r i) = (residueEncoding n k q).decode (x 0)
  /-- Both compositions have SNI at full order. -/
  sni : IsSNI U (n - 1) ∧ IsSNI D (n - 1)
  /-- Both compositions have PINI at every order. -/
  pini : ∀ t, IsPINI U t ∧ IsPINI D t
  /-- Sample Boolean shares uniformly and arithmetic shares uniformly in the canonical fibre. -/
  probing : 0 < n → IsProbingSecure U (xorEncoding n k) (n - 1) ∧ CanonicalProbing q D (n - 1)

private theorem trips {U : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    {D : Gadget (Fin 1) (Fin 1) n n (BitVec k) S V} (hw : q ≤ 2 ^ k)
    (hu : IsSNI U (n - 1)) (hd : IsSNI D (n - 1))
    (u : ∀ x r i, (xorSum (x 0)).toNat < q → xorSum (U.output x r i) = xorSum (x 0))
    (d : ∀ x r i, ResidueShares q (x 0) → ResidueShares q (D.output x r i) ∧
      (residueEncoding n k q).decode (D.output x r i) = (residueEncoding n k q).decode (x 0)) :
    RoundTrips q U D := by
  refine ⟨u, d, ⟨hu, hd⟩, fun t => ⟨hu.isPINI_each_order t, hd.isPINI_each_order t⟩, fun hn => ?_⟩
  cases n with
  | zero => omega
  | succ n => exact ⟨hu.isProbingSecure (xorEncoding_isPrivate n k), canonicalProbing hw hd.isNI⟩

/-- Both modular conversion circuits have the interface needed for a round trip. -/
def Forward (q : ℕ) (c : Rec.Circuit n k) : Prop :=
  c.WellFormed ∧ c.Complete ∧ IsSNI (c.toGadget (wordInterp k)) (n - 1) ∧
    ∀ x ρ i, ResidueShares q (x 0) →
      xorSum ((c.toGadget (wordInterp k)).output x ρ i) = (residueEncoding n k q).decode (x 0)

/-- The fold supplies the forward interface. -/
theorem a2bQ_forward (n k q : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) :
    Forward q (a2bQ n k q) :=
  ⟨a2bQ_wellFormed _ _ _, a2bQ_complete _ _ _, a2bQ_isSNI _ _ _, a2bQ_correct _ _ _ (NeZero.pos _) hk⟩

/-- The balanced tree supplies the forward interface. -/
theorem recA2BQ_forward (n k q : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) :
    Forward q (recA2BQ n k q) :=
  ⟨recA2BQ_wellFormed _ _ _, recA2BQ_complete _ _ _, recA2BQ_isSNI _ _ _,
    recA2BQ_correct _ _ _ (NeZero.pos _) hk⟩

/-- A conversion with canonical word outputs composes in both directions. -/
theorem Forward.roundTrips {c : Rec.Circuit n k} (ha : Forward q c) (hw : q ≤ 2 ^ k)
    {b : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hb : Converts q b) (hs : IsSNI b (n - 1)) :
    RoundTrips q ((c.toGadget (wordInterp k)).comp b) (b.comp (c.toGadget (wordInterp k))) := by
  obtain ⟨_, _, sec, val⟩ := ha
  apply trips hw (sec.comp hs) (hs.comp sec)
  · intro x r i hx
    exact (val (b.output x r.1) r.2 i (hb x r.1).1).trans (hb.decode x r.1 0 hx)
  intro x r i hx
  let y := (c.toGadget (wordInterp k)).output x r.1
  have e : xorSum (y 0) = (residueEncoding n k q).decode (x 0) := val _ _ _ hx
  have hy : (xorSum (y 0)).toNat < q := by
    rw [e, decode_eq_sum, residueWord_toNat hw]
    exact ZMod.val_lt _
  exact ⟨(hb.toNat y r.2 i).1, (hb.decode y r.2 i hy).trans e⟩

/-- Both residue tape compositions, with either forward conversion. -/
theorem residue_roundTrips (n k q : ℕ) [NeZero q] (hk : 2 * q ≤ 2 ^ k) :
    let b := residueB2A n k q
    let a := (a2bQ n k q).toGadget (wordInterp k)
    let c := (recA2BQ n k q).toGadget (wordInterp k)
    RoundTrips q (a.comp b) (b.comp a) ∧ RoundTrips q (c.comp b) (b.comp c) := by
  have pos : 1 ≤ k := by
    have := NeZero.pos q
    by_contra! he
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  have hw : q ≤ 2 ^ k := by omega
  have hb := residueB2A_converts n k q pos hw
  have hs := residueB2A_isSNI n k q pos
  exact ⟨(a2bQ_forward n k q hk).roundTrips hw hb hs,
    (recA2BQ_forward n k q hk).roundTrips hw hb hs⟩

/-- With a dividing modulus the two directions also compose as single word circuits. -/
theorem Forward.word_roundTrips {c : Rec.Circuit n k} (ha : Forward q c) (hd : q ∣ 2 ^ k) :
    let b := b2aQ n k q
    let u := seqCircuit c b (b2aQ_wellFormed n k q)
    let d := seqCircuit b c ha.1
    u.WellFormed ∧ u.Complete ∧ d.WellFormed ∧ d.Complete ∧
      RoundTrips q (u.toGadget (wordInterp k)) (d.toGadget (wordInterp k)) := by
  have hw := Nat.le_of_dvd (by positivity) hd
  have h := ha.roundTrips hw (b2aQ_converts n k q hd) (b2aQ_isSNI n k q)
  have cb := b2aQ_complete n k q
  refine ⟨seqCircuit_wellFormed _ _ _ ha.1, PINIJoined.seqCircuit_complete _ _ _ cb,
    seqCircuit_wellFormed _ _ _ (b2aQ_wellFormed n k q),
    PINIJoined.seqCircuit_complete _ _ _ ha.2.1, trips hw
      (seqCircuit_isSNI_of_comp _ (readsRands_of_complete ha.2.1) h.sni.1)
      (seqCircuit_isSNI_of_comp _ (readsRands_of_complete cb) h.sni.2) ?_ ?_⟩
  · intro x r i hx
    rw [seq_output]
    exact h.boolean x _ i hx
  · intro x r i hx
    rw [seq_output]
    exact h.arithmetic x _ i hx

end Masking.PINIModQ
