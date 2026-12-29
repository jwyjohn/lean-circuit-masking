/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.B2AProgram
public import Masking.Explore.PINIModQ.OutputLaw
public import Masking.Explore.PINIJoined.Direct

/-!
# Exact criterion for Boolean to arithmetic conversion on word tapes

For a modulus dividing the word count, a constant and one AND gate per
share suffice after the word conversion. An order zero witness and the
empty and singleton cases complete the existence criterion.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ PINIConv PINIMixed

variable {n k q : ℕ}

/-- The output function of a sequence uses the two independent tape blocks. -/
theorem seq_output (c d : Rec.Circuit n k) (h : c.WellFormed)
    (x : Fin 1 → Words n k) (ρ : Words (seqCircuit d c h).randCount k) :
    ((seqCircuit d c h).toGadget (wordInterp k)).output x ρ =
      ((d.toGadget (wordInterp k)).comp (c.toGadget (wordInterp k))).output x (seqRand d c ρ) :=
  funext fun i => funext fun j => seqMap_wire (c₁ := c) (c₂ := d) (h := h)
    (wordInterp k) x ρ (.inr (d.out i j))

/-- The output mask keeps exactly the residue for a divisor of the word count. -/
theorem lowShares_toNat (hd : q ∣ 2 ^ k) (x : Fin 1 → Words n k)
    (ρ : Words (lowShares n k q).randCount k) (j : Fin n) :
    (((lowShares n k q).toGadget (wordInterp k)).output x ρ 0 j).toNat = (x 0 j).toNat % q := by
  have small : q - 1 < 2 ^ k := by
    have pos : 0 < 2 ^ k := by positivity
    have := Nat.le_of_dvd pos hd
    omega
  refine (congrArg BitVec.toNat (sharewise_output
    (fun _ => .bin .and (.inp 0) (.const (BitVec.ofNat k (q - 1)))) x ρ 0 j)).trans ?_
  change (x 0 j &&& BitVec.ofNat k (q - 1)).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Valid output positions for the complete word circuit. -/
theorem b2aQ_wellFormed (n k q : ℕ) : (b2aQ n k q).WellFormed :=
  seqCircuit_wellFormed _ _ _
    (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (sharewise_buildOk _))

/-- The circuit has a port for every input and every random word. -/
theorem b2aQ_complete (n k q : ℕ) : (b2aQ n k q).Complete :=
  PINIJoined.seqCircuit_complete _ _ _ (recB2A_complete n k)

/-- Two gates per share and no extra randomness suffice for the output mask. -/
theorem b2aQ_cost (n k q : ℕ) :
    (b2aQ n k q).size = recB2AGates n k + 2 * n ∧
    (b2aQ n k q).randCount = recB2ARand n k := by
  rw [b2aQ, seqCircuit_size, recB2A_size, lowShares, sharewise_size_const, Nat.mul_comm 2]
  exact ⟨rfl, rfl⟩

/-- Conversion is exact on all input words and tapes for a divisor of the word count. -/
theorem b2aQ_converts (n k q : ℕ) (hd : q ∣ 2 ^ k) :
    Converts q ((b2aQ n k q).toGadget (wordInterp k)) := by
  let c := recB2A n k
  let d := lowShares n k q
  let f : BitVec k →+ ZMod q :=
    { toFun a := a.toNat
      map_zero' := by simp
      map_add' := by
        intro a b
        rw [BitVec.toNat_add, ← Nat.cast_add, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hd,
          ZMod.natCast_mod] }
  have pos := Nat.pos_of_dvd_of_pos hd (by positivity)
  intro x ρ
  let tape := seqRand d c ρ
  let y := (c.toGadget (wordInterp k)).output x tape.1
  have v (j : Fin n) :
      ((((b2aQ n k q).toGadget (wordInterp k)).output x ρ 0 j).toNat) = (y 0 j).toNat % q := by
    unfold b2aQ at ρ ⊢
    rw [seq_output]
    exact lowShares_toNat hd y tape.2 j
  refine ⟨fun j => (v j).trans_lt (Nat.mod_lt _ pos), ?_⟩
  calc
    _ = ∑ j, f (y 0 j) := Finset.sum_congr rfl fun j _ => by rw [v, ZMod.natCast_mod]; rfl
    _ = f (∑ j, y 0 j) := (map_sum f _ _).symm
    _ = _ := congrArg f (show ∑ j, y 0 j = xorSum (x 0) from recB2A_implements n k x tape.1 0)

/-- The output is a tuple of canonical words with the requested decoded secret. -/
theorem b2aQ_correct (n k q : ℕ) (hd : q ∣ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (b2aQ n k q).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < q) :
    let y := ((b2aQ n k q).toGadget (wordInterp k)).output x ρ i
    ResidueShares q y ∧ (residueEncoding n k q).decode y = xorSum (x 0) :=
  ⟨((b2aQ_converts n k q hd).toNat x ρ i).1, (b2aQ_converts n k q hd).decode x ρ i hx⟩

/-- Applying the public mask share by share preserves SNI at the full order. -/
theorem b2aQ_isSNI (n k q : ℕ) :
    IsSNI ((b2aQ n k q).toGadget (wordInterp k)) (n - 1) := by
  apply seqCircuit_isSNI_of_refresh_before (wordInterp k) _ _ (recB2A_isSNI n k)
  · exact readsRands_build _ _ _ _ _ _
  · exact (sharewise_isPINI _ _).isNI

/-- Probe isolation holds for each order. -/
theorem b2aQ_isPINI (n k q t : ℕ) : IsPINI ((b2aQ n k q).toGadget (wordInterp k)) t :=
  (b2aQ_isSNI n k q).isPINI_each_order t

/-- Uniform Boolean input sharings protect against one fewer probe than shares. -/
theorem b2aQ_isProbingSecure (n k q : ℕ) :
    IsProbingSecure ((b2aQ (n + 1) k q).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (b2aQ_isSNI (n + 1) k q).isProbingSecure (xorEncoding_isPrivate n k)

/-- Each fixed input produces the uniform law on canonical output sharings. -/
theorem b2aQ_uniform (n k q : ℕ) [NeZero q] (hn : 0 < n) (hd : q ∣ 2 ^ k)
    (x : Fin 1 → Words n k) :
    CanonicalOutput ((b2aQ n k q).toGadget (wordInterp k)) x ((xorSum (x 0)).toNat : ZMod q) :=
  (b2aQ_converts n k q hd).uniform hn (Nat.le_of_dvd (by positivity) hd) (b2aQ_isSNI n k q) x

/-- With at least two shares, even the existence of a correct positive-order PINI
word circuit with unrestricted output representatives requires a divisor of the word count. -/
theorem exists_pini_b2aQ_iff (n k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2 ^ k) (ht : 1 ≤ t) :
    (∃ c : Rec.Circuit (n + 2) k, c.WellFormed ∧ c.Complete ∧
      CorrectB2AQ q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) t) ↔
      q ∣ 2 ^ k := by
  constructor
  · rintro ⟨c, _, _, hc, hp⟩
    by_cases e : q = 1
    · simp [e]
    exact dvd_word_of_isNI_b2aQ (by omega) hk c hc hp.isNI ht
  intro hd
  exact ⟨_, b2aQ_wellFormed _ _ _, b2aQ_complete _ _ _, (b2aQ_converts _ _ _ hd).correct,
    b2aQ_isPINI _ _ _ _⟩

open Cslib.Circuits Word Coron CGV

/-- The order zero witness uses one constant and `n` XOR gates on `n + 1` shares.
All outputs are canonical when the input XOR is below the modulus. -/
theorem plainB2AQ_spec (n k : ℕ) :
    (plainB2AQ n k).WellFormed ∧ (plainB2AQ n k).Complete ∧
    (plainB2AQ n k).size = n + 1 ∧ (plainB2AQ n k).randCount = 0 ∧
    ∀ x ρ, List.ofFn (((plainB2AQ n k).toGadget (wordInterp k)).output x ρ 0) =
      xorSum (x 0) :: List.replicate n 0 := by
  let s := BuildState.empty (wordSignature k) (1 * (n + 1) + 0)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨a, t, et, ht, ha, va⟩ :=
    B2A.run_recombine (base := 1 * (n + 1)) (n := n) 0 u (shareIds (n + 1) 0)
      (valid_shares u 0 (by decide)) (by simp [shareIds]) (by simp [ur])
  let z := 1 * (n + 1) + 0 + s.size
  have e : (plainB2AQBody n k).run' = ([a :: List.replicate n z], t) :=
    (bind_run eu).trans (bind_run et)
  have valid : Valid t (a :: List.replicate n z) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ha
    rw [(List.mem_replicate.mp h).2]
    exact ht.valid hu.last
  have len : (a :: List.replicate n z).length = n + 1 := by simp
  have ok := Word.buildOk_single e (ht.ok.trans hu.ok) (by simp [ht.rand, ur]) valid len
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build _ _ _ _ _ _, ?_, rfl, fun x ρ => ?_⟩
  · change (plainB2AQBody n k).run'.2.size = _
    rw [e, ht.size, hu.size, show s.size = 0 from rfl]
    simp [Nat.add_comm]
  · have vz (v) : valAt t v z = 0 := (ht.old _ _ hu.last).trans (vu v)
    refine (Word.output_list e len x ρ 0).trans ?_
    rw [List.map_cons, List.map_replicate, va, vz]
    exact congrArg (fun w => w :: List.replicate n 0) (total_shares u x ρ 0)

/-- At any order, an exact word conversion exists precisely under this disjunction.
The output condition on the left even allows noncanonical words. -/
theorem exists_pini_b2aQ_all_iff (n k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2 ^ k) :
    (∃ c : Rec.Circuit n k, c.WellFormed ∧ c.Complete ∧
      CorrectB2AQ q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) t) ↔
      n ≤ 1 ∨ t = 0 ∨ q ∣ 2 ^ k := by
  constructor
  · intro h
    by_cases hn : n ≤ 1
    · exact Or.inl hn
    by_cases ht : t = 0
    · exact Or.inr (Or.inl ht)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact Or.inr (Or.inr ((exists_pini_b2aQ_iff m k q t hq hk (by omega)).mp h))
  intro h
  by_cases hd : q ∣ 2 ^ k
  · exact ⟨_, b2aQ_wellFormed _ _ _, b2aQ_complete _ _ _, (b2aQ_converts _ _ _ hd).correct,
      b2aQ_isPINI _ _ _ _⟩
  cases n with
  | zero =>
    exact ⟨_, recB2A_wellFormed 0 k, recB2A_complete _ _, fun x ρ _ => by simp [xorSum],
      recB2A_isPINI _ _ _⟩
  | succ n =>
    obtain ⟨hw, hc, _, _, val⟩ := plainB2AQ_spec n k
    refine ⟨_, hw, hc, fun x ρ _ => ?_, ?_⟩
    · let f := fun w : BitVec k => (w.toNat : ZMod q)
      have e := congrArg (fun l => (List.map f l).sum) (val x ρ)
      simpa [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ, Function.comp_def, f] using e
    rcases (show n = 0 ∨ t = 0 by omega) with rfl | rfl
    · exact (isSNI_zero _).isPINI_each_order _
    · exact MixedPINI.isPINI_zero _

end Masking.PINIModQ
