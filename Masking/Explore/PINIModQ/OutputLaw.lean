/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Necessity

/-!
# The output law for canonical arithmetic shares

For each residue choose a Boolean input that yields it. Include the
given input among these choices. Simulation of the output positions
then gives uniformity by the additive sharing theorem over the ring.
The probability interpretation of `SameDist` requires a nonempty tape space.
For an empty tape space the cross products in that predicate vanish.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

variable {n k q : ℕ} {R W : Type*}

/-- Every tape produces canonical shares whose ring sum represents the input XOR. -/
def Converts (q : ℕ) (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ (x : Fin 1 → Words n k) (ρ : R), ResidueShares q (G.output x ρ 0) ∧
    ∑ j, ((G.output x ρ 0 j).toNat : ZMod q) = ((xorSum (x 0)).toNat : ZMod q)

variable {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}

/-- Arithmetic correctness includes all Boolean sharings of residues. -/
theorem Converts.correct (h : Converts q G) : CorrectB2AQ q G :=
  fun x ρ _ => (h x ρ).2

/-- Each output word is in range. The natural remainder equals the input value modulo `q`. -/
theorem Converts.toNat (h : Converts q G) (x : Fin 1 → Words n k) (ρ : R) (i : Fin 1) :
    ResidueShares q (G.output x ρ i) ∧
      (∑ j, (G.output x ρ i j).toNat) % q = (xorSum (x 0)).toNat % q := by
  rw [Subsingleton.elim i 0]
  refine ⟨(h x ρ).1, ?_⟩
  have eq := (h x ρ).2
  rw [← Nat.cast_sum] at eq
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

/-- The arithmetic output decodes to the input word for canonical secrets. -/
theorem Converts.decode (h : Converts q G) (x : Fin 1 → Words n k) (ρ : R) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < q) :
    (residueEncoding n k q).decode (G.output x ρ i) = xorSum (x 0) := by
  simp only [residueEncoding, (h.toNat x ρ i).2, Nat.mod_eq_of_lt hx]
  simp

variable [NeZero q] [Fintype R] [DecidableEq W]

private theorem law_on_ring (hn : 0 < n) (hk : q ≤ 2 ^ k) (hc : CorrectB2AQ q G)
    (hs : OutputsSimulatable G (n - 1)) (x : Fin 1 → Words n k)
    (hx : ∀ ρ, ∑ j, ((G.output x ρ 0 j).toNat : ZMod q) = ((xorSum (x 0)).toNat : ZMod q)) :
    SameDist (fun ρ j => ((G.output x ρ 0 j).toNat : ZMod q))
      (fun y : (addEncoding n (ZMod q)).Sharing ((xorSum (x 0)).toNat : ZMod q) => y.val) := by
  let s : ZMod q := (xorSum (x 0)).toNat
  have pre (a : ZMod q) : ∃ u : Fin 1 → Words n k,
      (∀ ρ, ∑ j, ((G.output u ρ 0 j).toNat : ZMod q) = a) ∧ (a = s → u = x) := by
    by_cases e : a = s
    · exact ⟨x, fun ρ => (hx ρ).trans e.symm, fun _ => rfl⟩
    obtain ⟨b, hv⟩ := (xorEncoding_isShareBijective n k ⟨0, hn⟩
      (fun _ => 0)).surjective (residueWord k a)
    let v : Words n k := Function.update (fun _ => 0) ⟨0, hn⟩ b
    refine ⟨fun _ => v, fun ρ => ?_, fun he => (e he).elim⟩
    change xorSum v = residueWord k a at hv
    refine (hc _ ρ (by rw [hv, residueWord_toNat hk]; exact a.val_lt)).trans ?_
    rw [hv, residueWord_toNat hk, ZMod.natCast_zmod_val]
  choose f val keep using pre
  let H : Gadget (Fin 1) (Fin 1) 1 n (ZMod q) R W :=
    { wire := fun w u ρ => (G.wire w (f (u 0 0)) ρ).toNat
      out := G.out }
  let E : Encoding 1 (ZMod q) := ⟨fun z => z 0⟩
  have hi : Implements H E (addEncoding n (ZMod q)) (fun u => u) := by
    intro u ρ i
    rw [Subsingleton.elim i 0]
    exact val (u 0 0) ρ
  have ho : OutputsSimulatable H (n - 1) := by
    intro O hO u v _
    exact (hs O hO (f (u 0 0)) (f (v 0 0)) (by simp [AgreeOn])).comp
      (fun y i => ((y i).toNat : ZMod q))
  have law := ho.hasUniformOutput hi (addEncoding_isShareBijective _ _)
    (fun a => ⟨fun _ => a, rfl⟩) 0 (fun a => ⟨fun _ => a, rfl⟩) (fun _ _ => s)
  change SameDist (fun ρ j => ((G.output (f s) ρ 0 j).toNat : ZMod q))
    (fun y : (addEncoding n (ZMod q)).Sharing s => y.val) at law
  rwa [keep s rfl] at law

/-- Full SNI gives a count identity for unrestricted representatives. On a nonempty
tape space the output residues are uniform at each input with a canonical secret. -/
theorem CorrectB2AQ.uniform_residues (hc : CorrectB2AQ q G) (hn : 0 < n) (hk : q ≤ 2 ^ k)
    (hs : IsSNI G (n - 1)) (x : Fin 1 → Words n k) (hx : (xorSum (x 0)).toNat < q) :
    SameDist (fun ρ j => ((G.output x ρ 0 j).toNat : ZMod q))
      (fun y : (addEncoding n (ZMod q)).Sharing ((xorSum (x 0)).toNat : ZMod q) => y.val) :=
  law_on_ring hn hk hc hs.outputsSimulatable x (fun ρ => hc x ρ hx)

/-- For an arbitrary finite tape, full SNI requires a multiple of the full
residue fibre size even when the output words can exceed the modulus. -/
theorem dvd_pow_card_of_isSNI_b2aQ
    {B : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W} (hk : q ≤ 2 ^ k)
    (hc : CorrectB2AQ q B) (hs : IsSNI B n) : q ^ n ∣ Fintype.card R := by
  obtain ⟨x, hx⟩ := xorEncoding_isSurjective n k 0
  change xorSum x = 0 at hx
  have law := hc.uniform_residues (by omega) hk hs (fun _ => x)
    (by simpa [hx] using (NeZero.pos q))
  let s : ZMod q := (xorSum x).toNat
  obtain ⟨y, hy⟩ := addEncoding_isSurjective n (ZMod q) s
  have : Nonempty ((addEncoding (n + 1) (ZMod q)).Sharing s) := ⟨y, hy⟩
  have hd := card_dvd_of_subtype law
  rw [(addEncoding_isShareBijective _ _).card_sharing (by omega), ZMod.card,
    Nat.add_sub_cancel] at hd
  exact hd

/-- On a nonempty tape space this count identity gives the uniform canonical law
at every fixed input. -/
theorem Converts.uniform (hc : Converts q G) (hn : 0 < n) (hk : q ≤ 2 ^ k)
    (hs : IsSNI G (n - 1)) (x : Fin 1 → Words n k) :
    CanonicalOutput G x ((xorSum (x 0)).toNat : ZMod q) := by
  let s : ZMod q := (xorSum (x 0)).toNat
  let e := canonicalEquiv n hk s
  have law := (law_on_ring hn hk hc.correct hs.outputsSimulatable x (fun ρ => (hc x ρ).2)).comp
    (fun y j => residueWord k (y j))
  have keep (ρ : R) : (fun j => residueWord k ((G.output x ρ 0 j).toNat : ZMod q)) =
      G.output x ρ 0 := by
    funext j
    apply BitVec.eq_of_toNat_eq
    rw [residueWord_toNat hk, ZMod.val_cast_of_lt ((hc x ρ).1 j)]
  change SameDist (fun ρ j => residueWord k ((G.output x ρ 0 j).toNat : ZMod q))
    ((fun y : CanonicalSharing n k s => y.val) ∘ e) at law
  rw [funext keep] at law
  intro v
  specialize law v
  rw [count_comp_equiv, Fintype.card_congr e] at law
  exact law

end Masking.PINIModQ
