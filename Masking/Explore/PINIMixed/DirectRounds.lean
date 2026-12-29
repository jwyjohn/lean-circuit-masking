/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Joined

/-!
# Rounds with an addition on Boolean shares

Each step uses a right rotation, a Boolean adder, a key XOR, a left
rotation and a second XOR. Each step can read any of the input keys.
-/

@[expose] public section

namespace Masking.PINIMixed

open PINIJoined

variable {n k r t : ℕ}

/-- A word circuit with two inputs and one output. -/
abbrev AddCircuit (n k : ℕ) := MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n

/-- An addition with Boolean inputs and a Boolean output. -/
abbrev directCell (c : AddCircuit n k) : MCell n k :=
  MCell.ofCircuit c (fun _ => .bool) (fun _ => .bool) fun s _ => s 0 + s 1

/-- Append one round with the given addition circuit. -/
def directStep (c : AddCircuit n k) (a b : ℕ) (S : ArxNet n k r) (i : Fin r) : ArxNet n k r :=
  let p := S.net.toNetwork.input (.inr i)
  let N := ((((S.net.snoc (rotrCell n k a) fun _ => S.px).snoc
    (directCell c) fun j => if j = 0 then .inr 0 else .inl S.py).snoc
    (xorCell n k) fun j => if j = 0 then .inr 0 else .inl (.inl p)).snoc
    (rotlCell n k b) fun _ => .inl (.inl (.inl S.py))).snoc
    (xorCell n k) fun j => if j = 0 then .inr 0 else .inl (.inr 0)
  ⟨_, N, .inl (.inl (.inr 0)), .inr 0⟩

/-- Perform the requested number of five-cell rounds. -/
def directRounds (c : AddCircuit n k) (a b : ℕ) (key : ℕ → Fin r) : ℕ → ArxNet n k r
  | 0 => ⟨Fin 2 ⊕ Fin r, .nil, .inl 0, .inl 1⟩
  | m + 1 => directStep c a b (directRounds c a b key m) (key m)

/-- A correct PINI cell with a well-formed complete implementation. -/
structure MCell.Verified (C : MCell n k) (t : ℕ) : Prop where
  /-- The declared function is correct. -/
  correct : C.Correct
  /-- Every probe position satisfies the common PINI requirement. -/
  pini : C.IsPINI t
  /-- The cell counts come from a circuit. -/
  circuit : C.FromCircuit

/-- An addition circuit supplies the complete typed cell interface. -/
theorem directCell_verified {c : AddCircuit n k} (hw : c.WellFormed) (hc : c.Complete)
    (hi : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1)) (hp : IsPINI (c.toGadget (wordInterp k)) t) :
    (directCell c).Verified t :=
  ⟨hi, hp, ⟨2, 1, c, _, _, _, rfl, hw, hc⟩⟩

/-- Direct initialization of the carry gives a verified Boolean addition cell. -/
theorem carryAdd_cell (n k t : ℕ) : (directCell (carryAdd n k)).Verified t :=
  directCell_verified (carryAdd_wellFormed n k) (carryAdd_complete n k)
    (carryAdd_implements n k) (carryAdd_isPINI n k t)

/-- The full carry recurrence after a refresh gives a verified Boolean addition cell. -/
theorem piniAdd_cell (n k t : ℕ) : (directCell (piniAdd n k)).Verified t :=
  directCell_verified (piniAdd_wellFormed n k) (piniAdd_complete n k)
    (piniAdd_implements n k) (piniAdd_isPINI n k t)

namespace MNet

variable {ι κ μ : Type}

/-- Every cell in the network has a certificate at order `t`. -/
def Verified (N : MNet n k ι κ) (t : ℕ) : Prop := ∀ C ∈ N.cells, C.Verified t

/-- Appending a verified cell preserves all cell certificates. -/
theorem Verified.snoc {N : MNet n k ι κ} {C : MCell n k}
    (h : N.Verified t) (hc : C.Verified t) (f : C.cell.In → κ) :
    (N.snoc C f).Verified t := by
  intro D hd
  rw [cells_snoc, List.mem_append, List.mem_singleton] at hd
  exact hd.elim (h D) (fun e => e.symm ▸ hc)

variable [Fintype ι] [DecidableEq ι] [Fintype μ]

/-- A Boolean interface with exact network costs and a single circuit at those costs. -/
structure Performs (N : MNet n k ι κ) (out : μ → κ) (t g w : ℕ)
    (F : (ι → BitVec k) → μ → BitVec k) : Prop where
  /-- All connections respect their input domains. -/
  typed : N.WellTyped fun _ => .bool
  /-- Each selected output is Boolean. -/
  domain : ∀ i, N.dom (fun _ => .bool) (out i) = .bool
  /-- Every tape gives the intended decoded result. -/
  correct : Implements (N.gadget out) (xorEncoding n k) (xorEncoding n k) F
  /-- All cell wires and network inputs satisfy PINI. -/
  pini : Masking.IsPINI (N.gadget out) t
  /-- The input encoding gives privacy below the share count. -/
  probing : t < n → IsProbingSecure (N.gadget out) (xorEncoding n k) t
  /-- Sum of the declared gate counts. -/
  gates : N.gates = g
  /-- Sum of the declared random word counts. Tape cardinality uses
  `RandOk` for each cell. -/
  rands : N.rands = w
  /-- A single circuit computes the function with the same costs and order. -/
  circuit : CircuitFor n k t g w F

/-- Typed composition, input privacy and circuit realization for a Boolean interface. -/
theorem performs [Fintype κ] (N : MNet n k ι κ) (out : μ → κ)
    {g w : ℕ} {F : (ι → BitVec k) → μ → BitVec k}
    (h : N.Verified t) (ht : N.WellTyped (fun _ => .bool))
    (hd : ∀ i, N.dom (fun _ => .bool) (out i) = .bool)
    (he : ∀ s i, N.eval s (out i) = F s i) (hg : N.gates = g) (hw : N.rands = w) :
    N.Performs out t g w F := by
  have hi : Implements (N.gadget out) (xorEncoding n k) (xorEncoding n k) F := by
    intro x ρ i
    have hi := N.implementsWith (fun _ => .bool) ht (fun C hc => (h C hc).correct) x ρ (out i)
    simp only [hd] at hi
    exact hi.trans (he _ i)
  have hp := N.isPINI_gadget (t := t) (fun C hc => (h C hc).pini) out
  obtain ⟨c,wf,s,u,⟨E,o⟩,p⟩ := N.realizable (fun C hc => (h C hc).circuit) out
  refine ⟨ht, hd, hi, hp, fun hlt => probing_bool hlt hp, hg, hw,
    ⟨c, wf, s.trans hg, u.trans hw, p t (fun C hc => (h C hc).pini), ?_⟩⟩
  intro x ρ i
  rw [o]
  exact hi x (E ρ) i

end MNet

variable (c : AddCircuit n k) (a b : ℕ) (key : ℕ → Fin r)

/-- Every sharing in the direct rounds uses Boolean encoding. -/
theorem directRounds_typed (m : ℕ) :
    let S := directRounds c a b key m
    S.net.WellTyped (fun _ => .bool) ∧ ∀ p, S.net.dom (fun _ => .bool) p = .bool := by
  induction m with
  | zero => exact ⟨trivial, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨ht, hd⟩ := ih
    constructor
    · refine ⟨⟨⟨⟨⟨ht, fun _ => hd _⟩, fun i => ?_⟩, fun i => ?_⟩, fun _ => hd _⟩,
        fun i => ?_⟩
      all_goals
        dsimp only
        split
        · rfl
        · first | rfl | exact hd _
    · rintro (((((p | _) | _) | _) | _) | _)
      · exact hd p
      all_goals rfl

/-- The two selected words give precisely the state of the existing round function. -/
theorem directRounds_eval (s : Fin 2 ⊕ Fin r → BitVec k) (m : ℕ) :
    let S := directRounds c a b key m
    (S.net.eval s S.px, S.net.eval s S.py) = arxState a b key s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let S := directRounds c a b key m
    change arxFn a b (S.net.eval s (S.net.toNetwork.input (.inr (key m))))
      (S.net.eval s S.px, S.net.eval s S.py) = arxFn a b _ (arxState a b key s m)
    rw [MNet.eval_input, ← ih]

private theorem directStep_cost (S : ArxNet n k r) (i : Fin r) :
    (directStep c a b S i).net.gates = S.net.gates + (c.size + 8 * n) ∧
    (directStep c a b S i).net.rands = S.net.rands + c.randCount := by
  constructor
  · change S.net.gates + (rotrCell n k a).gates + c.size + (xorCell n k).gates +
      (rotlCell n k b).gates + (xorCell n k).gates = _
    rw [rotrCell_gates, rotlCell_gates, xorCell_gates]
    omega
  · rfl

/-- Two rotations and two XORs add eight gates per share to each addition. -/
theorem directRounds_cost (m : ℕ) :
    (directRounds c a b key m).net.gates = m * (c.size + 8 * n) ∧
    (directRounds c a b key m).net.rands = m * c.randCount := by
  induction m with
  | zero => simp [directRounds]
  | succ m ih =>
    obtain ⟨hg,hw⟩ := directStep_cost c a b (directRounds c a b key m) (key m)
    rw [directRounds, hg, hw, ih.1, ih.2, Nat.succ_mul m, Nat.succ_mul m]
    exact ⟨rfl, rfl⟩

private theorem directRounds_verified (h : (directCell c).Verified t) (m : ℕ) :
    (directRounds c a b key m).net.Verified t := by
  have hR : (rotrCell n k a).Verified t :=
    ⟨rotrCell_correct n k a, swCell_isPINI _ _ _ _ t,
      MCell.fromCircuit_build (sharewise_buildOk _) _ _ _⟩
  have hL : (rotlCell n k b).Verified t :=
    ⟨rotlCell_correct n k b, swCell_isPINI _ _ _ _ t,
      MCell.fromCircuit_build (sharewise_buildOk _) _ _ _⟩
  have hX : (xorCell n k).Verified t :=
    ⟨xorCell_correct n k, xorCell_isPINI n k t,
      MCell.fromCircuit_build (xorGadget_buildOk n k) _ _ _⟩
  induction m with
  | zero => simp [directRounds, MNet.Verified]
  | succ m ih => exact ((((ih.snoc hR _).snoc h _).snoc hX _).snoc hL _).snoc hX _

/-- The two current words of a network after any number of rounds. -/
abbrev ArxNet.out (S : ArxNet n k r) (i : Fin 2) := if i = 0 then S.px else S.py

/-- A verified Boolean addition cell gives PINI and one circuit for the rounds.
The probing privacy guarantee assumes `t < n`. -/
theorem directRounds_performs (m : ℕ) (h : (directCell c).Verified t) :
    let S := directRounds c a b key m
    S.net.Performs S.out t (m * (c.size + 8 * n)) (m * c.randCount)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  obtain ⟨hg, hw⟩ := directRounds_cost c a b key m
  obtain ⟨ht, hd⟩ := directRounds_typed c a b key m
  refine MNet.performs _ _ (directRounds_verified c a b key h m) ht (fun _ => hd _) ?_ hg hw
  intro s i
  rw [← directRounds_eval c a b key s m]
  unfold ArxNet.out
  split <;> rfl

/-- Exact direct carry round costs. Small sharings and widths need no fresh words. -/
theorem carryRounds (n k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    let S := directRounds (carryAdd n k) a b key m
    let g := if k ≤ 1 ∨ n ≤ 1 then n else n ^ 2 + 3 * n ^ 2 * (k - 1)
    let w := if k ≤ 1 ∨ n ≤ 1 then 0 else k * (n * (n - 1) / 2)
    S.net.Performs S.out t (m * (g + 8 * n)) (m * w)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  have h := directRounds_performs (carryAdd n k) a b key m (carryAdd_cell n k t)
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · obtain ⟨hg, hw⟩ := carryAdd_cost_small n k hs
    simpa only [hs, ite_true, hg, hw] using h
  · obtain ⟨hg, hw⟩ := carryAdd_cost n k (by omega) (by omega)
    simpa only [hs, ite_false, hg, hw] using h

/-- Exact costs of the rounds using the full carry recurrence. -/
theorem piniRounds (n k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    let S := directRounds (piniAdd n k) a b key m
    let g := if k ≤ 1 ∨ n ≤ 1 then n else n * (n - 1) + 3 * n ^ 2 * k + 1
    let w := if k ≤ 1 ∨ n ≤ 1 then 0 else (k + 1) * (n * (n - 1) / 2)
    S.net.Performs S.out t (m * (g + 8 * n)) (m * w)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  have h := directRounds_performs (piniAdd n k) a b key m (piniAdd_cell n k t)
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · obtain ⟨hg, hw⟩ := piniAdd_cost_small n k hs
    simpa only [hs, ite_true, hg, hw] using h
  · obtain ⟨hg, hw⟩ := piniAdd_cost n k (by omega) (by omega)
    simpa only [hs, ite_false, hg, hw] using h

end Masking.PINIMixed
