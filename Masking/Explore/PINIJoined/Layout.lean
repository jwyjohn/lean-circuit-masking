/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactProof
public import Masking.Explore.Refresh4.Four
public import Masking.LowerBounds.Refresh.Randomness

/-!
# Source coverage and random words in prefix addition

The second stage of a sequence adds a port for each new random word.
The first stage determines coverage of the old sources. In the compact
core, each position of a row refresh belongs to one unordered pair.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv Cslib.Circuits

/-- Sequencing preserves and reflects coverage of the first circuit's sources. -/
theorem seqCircuit_complete_iff {σ : Signature.{0}} {ι κ μ : Type*} {a b d : ℕ}
    (f : MaskedCircuit σ κ μ b d) (c : MaskedCircuit σ ι κ a b) (h : c.WellFormed) :
    (seqCircuit f c h).Complete ↔ c.Complete := by
  refine ⟨?_, seqCircuit_complete f c h⟩
  change Function.Surjective (seqSrc f c) → _
  intro hs p
  obtain ⟨i, hi⟩ := hs (p.map id (Fin.castAdd f.randCount))
  induction i using Fin.addCases with
  | left i =>
    refine ⟨i, ?_⟩
    cases p <;> cases e : c.src i <;> simp [seqSrc, e] at hi ⊢ <;> exact hi
  | right q =>
    cases p with
    | inl => simp [seqSrc] at hi
    | inr r =>
      simp only [seqSrc, Fin.addCases_right, Sum.map_inr, Sum.inr.injEq] at hi
      have hv := congrArg Fin.val hi
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega

/-- Adding a second operand preserves and reflects coverage of the unary circuit. -/
theorem onFirst_complete_iff {n k : ℕ}
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    (onFirst c).Complete ↔ c.Complete := by
  refine ⟨?_, onFirst_complete⟩
  intro hs p
  obtain ⟨i, hi⟩ := hs (p.map (fun v => (0, v.2)) id)
  change Fin (c.inputCount + n) at i
  induction i using Fin.addCases with
  | left i =>
    refine ⟨i, ?_⟩
    rcases p with ⟨j, l⟩ | q <;> rcases e : c.src i with ⟨a, b⟩ | r <;>
      simp [onFirst, e] at hi ⊢
    · exact ⟨Subsingleton.elim _ _, hi⟩
    · exact hi
  | right j => cases p <;> simp [onFirst] at hi

/-- Each prefix composition covers all inputs exactly when the operand circuit does. -/
theorem after_complete_iff {n k : ℕ}
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (h : c.WellFormed) :
    ((prefixAfter c h).Complete ↔ c.Complete) ∧
    ((compactAfter c h).Complete ↔ c.Complete) := by
  unfold prefixAfter compactAfter
  rw [seqCircuit_complete_iff, seqCircuit_complete_iff, onFirst_complete_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A pair uses an allocated position exactly for two different indices below `n`. -/
theorem pairOffset_in_range_iff (n i j : ℕ) :
    pairOffset n i j < n * (n - 1) / 2 ↔ i < n ∧ j < n ∧ i ≠ j := by
  rw [← CGV.pairs_length, pairOffset, List.idxOf_lt_length_iff, ISW.mem_pairs]
  omega

/-- Each random position has precisely two ordered pairs of endpoints. -/
theorem pairOffset_endpoints (n q : ℕ) (hq : q < n * (n - 1) / 2) :
    ∃ a b : ℕ, a < b ∧ b < n ∧ ∀ i j : ℕ,
      pairOffset n i j = q ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  rw [← CGV.pairs_length] at hq
  have hm := List.getElem_mem (l := iswPairs n) hq
  have he := (CGV.pairs_nodup n).idxOf_getElem q hq
  rcases e : (iswPairs n)[q] with ⟨a, b⟩
  rw [e] at hm he
  obtain ⟨hab, hbn⟩ := ISW.mem_pairs.mp hm
  refine ⟨a, b, hab, hbn, fun i j => ?_⟩
  rw [pairOffset]
  constructor
  · intro h
    have eq := List.getElem_idxOf (h.trans_lt hq)
    simp only [h, e, Prod.mk.injEq] at eq
    omega
  · intro h
    rw [show min i j = a by omega, show max i j = b by omega, he]

/-- At four shares and `k ≥ 2`, `fourRefresh` minimizes words among complete,
well-formed 3-SNI XOR identity refreshes before `compactCore`. The composition
saves three words and costs six extra gates relative to `compactAdd`. -/
theorem compactAfter_four_minimum (k : ℕ) (hk : 2 ≤ k) :
    let h : (fourRefresh k).WellFormed :=
      MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k)
    let a := compactAfter (fourRefresh k) h
    a.WellFormed ∧ a.Complete ∧
    Implements (a.toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k)
      (fun s _ => s 0 + s 1) ∧
    (∀ t, IsPINI (a.toGadget (wordInterp k)) t) ∧
    a.size = (compactAdd 4 k).size + 6 ∧ a.randCount + 3 = (compactAdd 4 k).randCount ∧
    IsLeast {r | ∃ (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4)
        (w : c.WellFormed), c.Complete ∧
        Implements (c.toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k) (fun s => s) ∧
        IsSNI (c.toGadget (wordInterp k)) 3 ∧ (compactAfter c w).randCount = r} a.randCount := by
  intro h a
  have hc : (fourRefresh k).Complete := by
    unfold fourRefresh Netlist.circuit
    exact MaskedCircuit.complete_build _ _ _ _ _ _
  have hi : Implements ((fourRefresh k).toGadget (wordInterp k)) (xorEncoding 4 k)
      (xorEncoding 4 k) (fun s => s) := by
    intro x ρ i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact fourRefresh_implements k x ρ 0
  have hp := fourRefresh_isSNI k hk
  obtain ⟨w, c, i, p⟩ := compactAfter_spec (fourRefresh k) h hc hi hp
  refine ⟨w, c, i, p, ?_, ?_, ⟨_, h, hc, hi, hp, rfl⟩, ?_⟩
  · unfold a
    rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ 4 ≤ 1) by omega),
      (compactAfter_cost (fourRefresh k) h).1, (compactAfter_cost _ _).1,
      fourRefresh_size, fullRefresh_size]
    omega
  · rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ 4 ≤ 1) by omega)]
    change 3 + (compactCore 4 k).randCount + 3 = 6 + (compactCore 4 k).randCount
    omega
  · rintro _ ⟨b, hb, _, bi, bp, rfl⟩
    rw [(compactAfter_cost b hb).2, show a.randCount = 3 + (compactCore 4 k).randCount from rfl]
    exact Nat.add_le_add_right (b.le_randCount_of_xorRefresh (by omega) bp bi) _

end Masking.PINIJoined
