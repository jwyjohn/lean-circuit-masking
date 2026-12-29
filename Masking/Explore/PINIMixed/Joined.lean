/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Flat
public import Masking.Explore.PINIConv.KSBounds
public import Masking.Explore.PINIJoined.CarryProof
public import Masking.Explore.PINIJoined.EvenA2B
public import Masking.Explore.PINILimits.RandomSpace

/-!
# Conversions in Boolean addition and rounds

Each certificate uses the circuit layout and the two counts of that circuit.
The network theorems keep every cell wire. The circuit theorems use the
realization of the same networks. Privacy uses fewer probes than shares.
-/

@[expose] public section

namespace Masking.PINIMixed

open PINIConv PINIJoined

variable {n k r t : ℕ}

/-- A word circuit with one input sharing and one output sharing. -/
abbrev ConvCircuit (n k : ℕ) := MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n

/-- A complete circuit with exact costs and a specified cell predicate.
The six conversion instances use `Conv.IsB2A` or `Conv.IsA2B`. -/
structure Conv.Valid (c : ConvCircuit n k) (direction : Conv n k → Prop) (g w : ℕ) : Prop where
  /-- Every output selects a wire. -/
  wf : c.WellFormed
  /-- Every input share and random word has a port. -/
  complete : c.Complete
  /-- The cell satisfies the supplied predicate. -/
  correct : direction (Conv.ofCircuit c)
  /-- The cell has PINI at every order. -/
  pini : ∀ t, IsPINI (Conv.ofCircuit c).gadget t
  /-- Count all gates, including constants. -/
  gates : (Conv.ofCircuit c).gates = g
  /-- Count all declared random words. -/
  rands : (Conv.ofCircuit c).rands = w

/-- The two-share prefix circuit uses one refresh and four words in total. -/
theorem logA2B_cell (k : ℕ) :
    Conv.Valid (logA2B k) Conv.IsA2B (28 * ksRounds k - 1) 4 :=
  ⟨logA2B_wellFormed k, seqCircuit_complete _ _ _ (MaskedCircuit.complete_build _ _ _ _ _ _),
    logA2B_implements k, logA2B_isPINI k, logA2B_size k, logA2B_randCount k⟩

/-- The two-share B2A with an even mask uses one full word port. -/
theorem evenB2A_cell (k : ℕ) : Conv.Valid (evenB2A k) Conv.IsB2A 22 1 :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (evenB2A_buildOk k),
    MaskedCircuit.complete_build _ _ _ _ _ _, evenB2A_implements k, evenB2A_isPINI k,
    evenB2A_size k, evenB2A_randCount k⟩

/-- The even-mask A2B counts the initial gates also at width zero. -/
theorem evenA2B_cell (k : ℕ) : Conv.Valid (evenA2B k) Conv.IsA2B (14 + 6 * (k - 1)) 1 :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (evenA2B_buildOk k),
    MaskedCircuit.complete_build _ _ _ _ _ _, evenA2B_implements k, evenA2B_isPINI k,
    evenA2B_size_all k, evenA2B_randCount k⟩

/-- The prefix conversion has one shared zero gate at every share count. -/
theorem ksCgvA2B_cell (n k : ℕ) :
    Conv.Valid (ksCgvA2B n k) Conv.IsA2B (ksCgvGates n k + 1) (ksCgvRand n k) :=
  ⟨ksCgvA2B_wellFormed n k, ksCgvA2B_complete n k, ksCgvA2B_implements n k,
    ksCgvA2B_isPINI n k, ksCgvA2B_size n k, ksCgvA2B_randCount n k⟩

/-- The Coron conversion includes its constant gate. -/
theorem coronB2A_cell (n k : ℕ) :
    Conv.Valid (coronB2A n k) Conv.IsB2A (coronGates n + 1) (coronRand n) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (coronB2A_buildOk n k),
    MaskedCircuit.complete_build _ _ _ _ _ _, Conv.coron_isB2A n k, Conv.coron_isPINI n k,
    Conv.coron_gates n k, Conv.coron_rands n k⟩

/-- BCZ gives a cell at every share count. With no shares both decoders give zero. -/
theorem bczB2A_cell (n k : ℕ) :
    Conv.Valid (bczB2A n k) Conv.IsB2A (bczGates n + 1) (bczRand n) := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (bczB2A_buildOk n k),
    MaskedCircuit.complete_build _ _ _ _ _ _, ?_, ?_, Conv.bcz_gates n k, Conv.bcz_rands n k⟩
  · cases n with
    | zero =>
      intro x ρ i
      simp [addEncoding, xorEncoding, xorSum_zero]
    | succ n => exact Conv.bcz_isB2A _ k (by omega)
  · cases n with
    | zero => exact (MixedPINI.isPINI_zero (Conv.bcz 0 k).gadget).each_order
    | succ n => exact Conv.bcz_isPINI _ k (by omega)

/-- A Boolean function has one well-formed PINI circuit at the stated costs. -/
def CircuitFor {ι κ : Type} [Fintype κ] (n k t g w : ℕ)
    (F : (ι → BitVec k) → κ → BitVec k) : Prop :=
  ∃ c : MaskedCircuit (wordSignature k) ι κ n n,
    c.WellFormed ∧ c.size = g ∧ c.randCount = w ∧ IsPINI (c.toGadget (wordInterp k)) t ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) F

/-- PINI implies privacy of Boolean inputs below the share count. -/
theorem probing_bool {ι κ R W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype R] [DecidableEq W] {G : Gadget ι κ n n (BitVec k) R W}
    (ht : t < n) (h : IsPINI G t) : IsProbingSecure G (xorEncoding n k) t := by
  cases n with
  | zero => omega
  | succ n => exact h.isNI.isProbingSecure ((xorEncoding_isPrivate n k).mono (by omega))

/-- Both networks have privacy when `t < n`. Each order admits one circuit
for addition and one for each choice of rounds, rotations and key schedule. -/
def ConversionUse (B A : Conv n k) (g w : ℕ) : Prop :=
  (∀ t, t < n → IsProbingSecure ((convAdder B A).gadget adderOut) (xorEncoding n k) t) ∧
  (∀ t, CircuitFor n k t g w (fun (s : Fin 2 → BitVec k) (_ : Fin 1) => s 0 + s 1)) ∧
  ∀ {r : ℕ} (a b : ℕ) (key : ℕ → Fin r) (m t : ℕ),
    (t < n → IsProbingSecure (arxRounds B A a b key m).gadget (xorEncoding n k) t) ∧
    CircuitFor n k t (m * (g + 8 * n)) (m * w) (fun s (i : Fin 2) =>
      if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2)

variable {B A : ConvCircuit n k} {gB gA wB wA : ℕ}

/-- Two valid conversion certificates give both circuit realizations and network
privacy for `t < n`. Each certificate includes correctness, PINI, layout and cost. -/
theorem conversionUse (hB : Conv.Valid B Conv.IsB2A gB wB)
    (hA : Conv.Valid A Conv.IsA2B gA wA) :
    ConversionUse (Conv.ofCircuit B) (Conv.ofCircuit A) (2 * gB + n + gA) (2 * wB + wA) := by
  have gb : B.size = gB := hB.gates
  have ga : A.size = gA := hA.gates
  have wb : B.randCount = wB := hB.rands
  have wa : A.randCount = wA := hA.rands
  refine ⟨fun t ht => probing_bool ht (convAdder_isPINI (hB.pini t) (hA.pini t)), ?_, ?_⟩
  · intro t
    rw [← gb, ← ga, ← wb, ← wa]
    exact exists_convAdder_circuit hB.wf hB.complete hA.wf hA.complete hB.correct hA.correct
      (hB.pini t) (hA.pini t)
  · intro r a b key m t
    refine ⟨fun ht => probing_bool ht (arxRounds_isPINI a b key (hB.pini t) (hA.pini t) m), ?_⟩
    rw [show 2 * gB + n + gA + 8 * n = 2 * gB + gA + 9 * n by omega, ← gb, ← ga, ← wb, ← wa]
    exact exists_arxRounds_circuit hB.wf hB.complete hA.wf hA.complete hB.correct hA.correct
      (hB.pini t) (hA.pini t) a b key m

/-- Six random words suffice for one addition or one round with the even and prefix cells. -/
theorem evenLog_use (k : ℕ) :
    ConversionUse (Conv.ofCircuit (evenB2A k)) (Conv.ofCircuit (logA2B k))
      (46 + (28 * ksRounds k - 1)) 6 :=
  conversionUse (evenB2A_cell k) (logA2B_cell k)

/-- Privacy and single circuits for the Coron and prefix cells. -/
theorem coronKs_use (n k : ℕ) :
    ConversionUse (Conv.coron n k) (Conv.ofCircuit (ksCgvA2B n k))
      (2 * (coronGates n + 1) + n + (ksCgvGates n k + 1)) (2 * coronRand n + ksCgvRand n k) :=
  conversionUse (coronB2A_cell n k) (ksCgvA2B_cell n k)

/-- Privacy and single circuits for the BCZ and prefix cells. -/
theorem bczKs_use (n k : ℕ) :
    ConversionUse (Conv.bcz n k) (Conv.ofCircuit (ksCgvA2B n k))
      (2 * (bczGates n + 1) + n + (ksCgvGates n k + 1)) (2 * bczRand n + ksCgvRand n k) :=
  conversionUse (bczB2A_cell n k) (ksCgvA2B_cell n k)

/-- Function, PINI and costs of the networks for a certified pair. -/
theorem conversion_networks (hB : Conv.Valid B Conv.IsB2A gB wB)
    (hA : Conv.Valid A Conv.IsA2B gA wA) (t a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let D := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
    let S := arxRounds (Conv.ofCircuit B) (Conv.ofCircuit A) a b key m
    IsPINI (D.gadget adderOut) t ∧ IsPINI S.gadget t ∧
    Implements (D.gadget adderOut) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧
    Implements S.gadget (xorEncoding n k) (xorEncoding n k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) ∧
    D.gates = 2 * gB + n + gA ∧ D.rands = 2 * wB + wA ∧
    S.net.gates = m * (2 * gB + gA + 9 * n) ∧ S.net.rands = m * (2 * wB + wA) := by
  refine ⟨convAdder_isPINI (hB.pini t) (hA.pini t),
    arxRounds_isPINI a b key (hB.pini t) (hA.pini t) m, convAdder_implements hB.correct hA.correct,
    arxRounds_implements a b key hB.correct hA.correct m, ?_, ?_, ?_, ?_⟩
  · rw [convAdder_gates, hB.gates, hA.gates]
  · rw [convAdder_rands, hB.rands, hA.rands]
  · rw [arxRounds_gates, hB.gates, hA.gates]
  · rw [arxRounds_rands, hB.rands, hA.rands]

/-- The even B2A and the two-share prefix A2B in the adder and the rounds. -/
theorem evenLog_networks (k t a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let B := Conv.ofCircuit (evenB2A k)
    let A := Conv.ofCircuit (logA2B k)
    let D := convAdder B A
    let S := arxRounds B A a b key m
    IsPINI (D.gadget adderOut) t ∧ IsPINI S.gadget t ∧
    Implements (D.gadget adderOut) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s _ => s 0 + s 1) ∧
    Implements S.gadget (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) ∧
    D.gates = 46 + (28 * ksRounds k - 1) ∧ D.rands = 6 ∧
    S.net.gates = m * (44 + (28 * ksRounds k - 1) + 18) ∧ S.net.rands = 6 * m := by
  rw [Nat.mul_comm 6 m]
  exact conversion_networks (evenB2A_cell k) (logA2B_cell k) t a b key m

/-- Coron and the prefix conversion in the adder and the rounds. -/
theorem coronKs_networks (n k t a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let B := Conv.coron n k
    let A := Conv.ofCircuit (ksCgvA2B n k)
    let D := convAdder B A
    let S := arxRounds B A a b key m
    IsPINI (D.gadget adderOut) t ∧ IsPINI S.gadget t ∧
    Implements (D.gadget adderOut) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧
    Implements S.gadget (xorEncoding n k) (xorEncoding n k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) ∧
    D.gates = 2 * (coronGates n + 1) + n + (ksCgvGates n k + 1) ∧
    D.rands = 2 * coronRand n + ksCgvRand n k ∧
    S.net.gates = m * (2 * (coronGates n + 1) + (ksCgvGates n k + 1) + 9 * n) ∧
    S.net.rands = m * (2 * coronRand n + ksCgvRand n k) :=
  conversion_networks (coronB2A_cell n k) (ksCgvA2B_cell n k) t a b key m

/-- BCZ and the prefix conversion in the adder and the rounds. -/
theorem bczKs_networks (n k t a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let B := Conv.bcz n k
    let A := Conv.ofCircuit (ksCgvA2B n k)
    let D := convAdder B A
    let S := arxRounds B A a b key m
    IsPINI (D.gadget adderOut) t ∧ IsPINI S.gadget t ∧
    Implements (D.gadget adderOut) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧
    Implements S.gadget (xorEncoding n k) (xorEncoding n k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) ∧
    D.gates = 2 * (bczGates n + 1) + n + (ksCgvGates n k + 1) ∧
    D.rands = 2 * bczRand n + ksCgvRand n k ∧
    S.net.gates = m * (2 * (bczGates n + 1) + (ksCgvGates n k + 1) + 9 * n) ∧
    S.net.rands = m * (2 * bczRand n + ksCgvRand n k) :=
  conversion_networks (bczB2A_cell n k) (ksCgvA2B_cell n k) t a b key m

/-- Correct conversion circuits with a common PINI order `t ≥ 1` and `n,k ≥ 2`
require at least three independent words per addition or round. -/
theorem three_words {n k t r : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (B A : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hb : (Conv.ofCircuit B).IsB2A) (ha : (Conv.ofCircuit A).IsA2B)
    (pb : IsPINI (B.toGadget (wordInterp k)) t) (pa : IsPINI (A.toGadget (wordInterp k)) t)
    (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    3 ≤ (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands ∧
      3*m ≤ (arxRounds (Conv.ofCircuit B) (Conv.ofCircuit A) a b key m).net.rands :=
  conversion_rands_lower PINILimits.one_le_randCount_of_isPINI_b2a
    PINILimits.one_le_randCount_of_isPINI_a2b hn hk ht B A hb ha pb pa a b key m

/-- The refreshed adder saves gates at every width and share count. -/
theorem piniAdd_vs_coronCgvAdder (n k : ℕ) :
    (piniAdd n k).size < (coronCgvAdder n k).gates ∧
    (piniAdd n k).randCount ≤ (coronCgvAdder n k).rands ∧
    ((piniAdd n k).randCount < (coronCgvAdder n k).rands ↔ 2 ≤ n) :=
  piniAdd_vs_conversion n k _ _ (coronCgvAdder_gates n k) (coronCgvAdder_rands n k)

/-- Direct carry initialization also saves gates at every width and share count. -/
theorem carryAdd_vs_coronCgvAdder (n k : ℕ) :
    (carryAdd n k).size < (coronCgvAdder n k).gates ∧
    (carryAdd n k).randCount ≤ (coronCgvAdder n k).rands ∧
    ((carryAdd n k).randCount < (coronCgvAdder n k).rands ↔ 2 ≤ n) :=
  carryAdd_vs_conversion n k _ _ (coronCgvAdder_gates n k) (coronCgvAdder_rands n k)

end Masking.PINIMixed
