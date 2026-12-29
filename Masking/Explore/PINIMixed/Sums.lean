/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.DirectRounds

/-!
# Two networks for a sum of words

The direct network stays in the Boolean domain. The conversion network
converts each operand once and converts only the final sum back to Boolean.
Both networks keep each input available for later use.
-/

@[expose] public section

namespace Masking.PINIMixed

variable {n k m t : ℕ} {ι : Type} [Fintype ι]

/-- A partial sum and its position in a typed network. -/
structure SumNet (n k : ℕ) (ι : Type) where
  /-- Indices of all sharings so far. -/
  Idx : Type
  [finiteIdx : Fintype Idx]
  /-- The cells that compute the partial sum. -/
  net : MNet n k ι Idx
  /-- Position of the sum. -/
  pos : Idx

attribute [instance] SumNet.finiteIdx

/-- Select the sum as the only output. -/
abbrev SumNet.out (S : SumNet n k ι) (_ : Fin 1) := S.pos

/-- A right fold of a Boolean addition circuit over the selected inputs. -/
def directFold (c : AddCircuit n k) : (m : ℕ) → (Fin (m + 1) → ι) → SumNet n k ι
  | 0, f => ⟨ι, .nil, f 0⟩
  | m + 1, f =>
    let S := directFold c m (fun i => f i.succ)
    ⟨_, S.net.snoc (directCell c) (fun j =>
      if j = 0 then S.net.toNetwork.input (f 0) else S.pos), .inr 0⟩

/-- A right fold that keeps each partial sum in the arithmetic domain. -/
def arithFold (B : Conv n k) : (m : ℕ) → (Fin (m + 1) → ι) → SumNet n k ι
  | 0, f => ⟨_, MNet.nil.snoc B.b2aCell (fun _ => f 0), .inr 0⟩
  | m + 1, f =>
    let S := arithFold B m (fun i => f i.succ)
    ⟨_, (S.net.snoc B.b2aCell (fun _ => S.net.toNetwork.input (f 0))).snoc (addCell n k)
      (fun j => if j = 0 then .inr 0 else .inl S.pos), .inr 0⟩

/-- A sum of `m + 1` words with `m` direct Boolean additions. -/
def directSum (c : AddCircuit n k) (m : ℕ) : SumNet n k (Fin (m + 1)) :=
  directFold c m id

/-- A sum of `m + 1` words with one final A2B. The case `m = 0` is a round trip. -/
def convSum (B A : Conv n k) (m : ℕ) : SumNet n k (Fin (m + 1)) :=
  let S := arithFold B m id
  ⟨_, S.net.snoc A.a2bCell (fun _ => S.pos), .inr 0⟩

private theorem directFold_cost (c : AddCircuit n k) (m : ℕ) (f : Fin (m + 1) → ι) :
    (directFold c m f).net.gates = m * c.size ∧
    (directFold c m f).net.rands = m * c.randCount := by
  induction m with
  | zero => simp [directFold]
  | succ m ih =>
    obtain ⟨hg,hw⟩ := ih fun i => f i.succ
    rw [directFold, Nat.succ_mul m, Nat.succ_mul m, ← hg, ← hw]
    exact ⟨rfl,rfl⟩

/-- All costs of direct summation are costs of the addition copies. -/
theorem directSum_cost (c : AddCircuit n k) (m : ℕ) :
    (directSum c m).net.gates = m * c.size ∧ (directSum c m).net.rands = m * c.randCount :=
  directFold_cost c m id

private theorem arithFold_cost (B : Conv n k) (m : ℕ) (f : Fin (m + 1) → ι) :
    (arithFold B m f).net.gates = (m + 1) * B.gates + m * n ∧
    (arithFold B m f).net.rands = (m + 1) * B.rands := by
  induction m with
  | zero =>
    change 0 + B.gates = _ ∧ 0 + B.rands = _
    simp
  | succ m ih =>
    obtain ⟨hg,hw⟩ := ih fun i => f i.succ
    let S := arithFold B m (fun i => f i.succ)
    change S.net.gates + B.gates + (addCell n k).gates = _ ∧ S.net.rands + B.rands + 0 = _
    unfold S
    rw [hg, hw, addCell_gates]
    constructor <;> ring

/-- The final conversion costs the same for every number of operands. -/
theorem convSum_cost (B A : Conv n k) (m : ℕ) :
    (convSum B A m).net.gates = (m + 1) * B.gates + m * n + A.gates ∧
    (convSum B A m).net.rands = (m + 1) * B.rands + A.rands := by
  obtain ⟨hg,hw⟩ := arithFold_cost (ι := Fin (m + 1)) B m id
  exact ⟨congrArg (· + A.gates) hg, congrArg (· + A.rands) hw⟩

/-- A certified input conversion supplies a verified B2A cell at every order. -/
theorem Conv.Valid.b2a {B : ConvCircuit n k} {g w : ℕ} (h : Conv.Valid B Conv.IsB2A g w)
    (t : ℕ) : (Conv.ofCircuit B).b2aCell.Verified t :=
  ⟨h.correct, h.pini t, ⟨1,1,B,fun _ => .bool,fun _ => .arith,id,rfl,h.wf,h.complete⟩⟩

/-- A certified output conversion supplies a verified A2B cell at every order. -/
theorem Conv.Valid.a2b {A : ConvCircuit n k} {g w : ℕ} (h : Conv.Valid A Conv.IsA2B g w)
    (t : ℕ) : (Conv.ofCircuit A).a2bCell.Verified t :=
  ⟨h.correct, h.pini t, ⟨1,1,A,fun _ => .arith,fun _ => .bool,id,rfl,h.wf,h.complete⟩⟩

private def PartialSum (S : SumNet n k ι) (f : Fin (m + 1) → ι) (d : Dom) (t : ℕ) : Prop :=
  S.net.Verified t ∧ S.net.WellTyped (fun _ => .bool) ∧
    S.net.dom (fun _ => .bool) S.pos = d ∧
    ∀ s, S.net.eval s S.pos = ∑ i, s (f i)

private theorem directFold_spec {c : AddCircuit n k} (hc : (directCell c).Verified t)
    (m : ℕ) (f : Fin (m + 1) → ι) : PartialSum (directFold c m f) f .bool t := by
  induction m with
  | zero =>
    refine ⟨fun _ h => False.elim (List.not_mem_nil h), trivial, rfl, fun s => ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | succ m ih =>
    obtain ⟨h,ht,hd,he⟩ := ih fun i => f i.succ
    refine ⟨h.snoc hc _, ⟨ht, fun j => ?_⟩, rfl, fun s => ?_⟩
    · dsimp only
      split
      · exact MNet.dom_input _ _ _
      · exact hd
    · let S := directFold c m (fun i => f i.succ)
      change S.net.eval s (S.net.toNetwork.input (f 0)) + S.net.eval s S.pos = _
      rw [MNet.eval_input, Fin.sum_univ_succ]
      exact congrArg (s (f 0) + ·) (he s)

private theorem arithFold_spec {B : Conv n k} (hb : B.b2aCell.Verified t)
    (m : ℕ) (f : Fin (m + 1) → ι) : PartialSum (arithFold B m f) f .arith t := by
  have hn : (MNet.nil : MNet n k ι ι).Verified t := by simp [MNet.Verified]
  have ha : (addCell n k).Verified t :=
    ⟨addCell_correct n k, addCell_isPINI n k t,
      MCell.fromCircuit_build (addGadget_buildOk n k) _ _ _⟩
  induction m with
  | zero =>
    refine ⟨hn.snoc hb _, ⟨trivial, fun _ => rfl⟩, rfl, fun s => ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | succ m ih =>
    obtain ⟨h,ht,hd,he⟩ := ih fun i => f i.succ
    refine ⟨(h.snoc hb _).snoc ha _, ⟨⟨ht, fun _ => MNet.dom_input _ _ _⟩, fun j => ?_⟩,
      rfl, fun s => ?_⟩
    · dsimp only
      split
      · rfl
      · exact hd
    · let S := arithFold B m (fun i => f i.succ)
      change S.net.eval s (S.net.toNetwork.input (f 0)) + S.net.eval s S.pos = _
      rw [MNet.eval_input, Fin.sum_univ_succ]
      exact congrArg (s (f 0) + ·) (he s)

/-- Direct Boolean summation computes the modular sum, has PINI, and
admits a single circuit with the stated gate and tape counts. -/
theorem directSum_performs {c : AddCircuit n k} (hc : (directCell c).Verified t) (m : ℕ) :
    let D := directSum c m
    D.net.Performs D.out t (m * c.size) (m * c.randCount) (fun s _ => ∑ i, s i) := by
  obtain ⟨h,ht,hd,he⟩ := directFold_spec (ι := Fin (m + 1)) hc m id
  obtain ⟨hg,hw⟩ := directSum_cost c m
  exact MNet.performs _ _ h ht (fun _ => hd) (fun s _ => he s) hg hw

/-- Arithmetic summation with Boolean endpoints computes the same sum.
The network and its single circuit have the same costs and PINI order. -/
theorem convSum_performs {B A : Conv n k} (hb : B.b2aCell.Verified t)
    (ha : A.a2bCell.Verified t) (m : ℕ) :
    let S := convSum B A m
    S.net.Performs S.out t ((m + 1) * B.gates + m * n + A.gates)
      ((m + 1) * B.rands + A.rands) (fun s _ => ∑ i, s i) := by
  obtain ⟨h,ht,hd,he⟩ := arithFold_spec (ι := Fin (m + 1)) hb m id
  obtain ⟨hg,hw⟩ := convSum_cost B A m
  exact MNet.performs _ _ (h.snoc ha _) ⟨ht, fun _ => hd⟩ (fun _ => rfl)
    (fun s _ => he s) hg hw

end Masking.PINIMixed
