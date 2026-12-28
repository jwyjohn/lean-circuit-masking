/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Explore.Refresh4.Criterion

/-!
# The least simulation set of an XOR-affine observation

Let each observed word be XOR-affine in the shares and the random words together. Then there is a least
set of shares that is sufficient for a simulator. The share `j` of the input `l` is in this set if and
only if the randomness cannot cancel some change of this share alone.

Thus strong non-interference of a circuit with XOR-affine gates is a condition on the number of
elements of one set for each choice of probes. The linear checker in
`MaskingTest/Explore/Refresh4/Checker.lean` is made to examine this condition. This file has no proof that
the code of the checker computes the set `Masking.neededShares`. For such a proof, two steps are
missing: the equivalence of the cancellation with a condition on the row space over `GF(2)`, and the
correctness of the elimination in the code.

## Main definitions

* `Masking.IsXorAffineObs obs`: each observed word is XOR-affine.
* `Masking.neededShares obs l`: the shares of the input `l` that a simulator needs.

## Main statements

* `Masking.simulatable_iff_neededShares`: an XOR-affine observation is simulatable from `S` if and only
  if `S` contains the needed shares.
* `Masking.isSNI_iff_neededShares`: the condition for `t`-SNI.
* `Masking.MaskedCircuit.isSNI_iff_neededShares`: the same condition for a circuit over
  `wordSignature k` without a gate that is not XOR-affine.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k m n : ℕ} {ι P : Type*}

/-! ### Observations -/

/-- Each observed word is XOR-affine in the shares and the random words together. -/
def IsXorAffineObs (obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k) : Prop :=
  ∀ x x' r r' p, obs (fun i j => x i j ^^^ x' i j) (fun q => r q ^^^ r' q) p =
    obs x r p ^^^ obs x' r' p ^^^ obs (fun _ _ => 0) (fun _ => 0) p

/-- The input with the value `v` for the share `j` of the input `l`. All other shares are zero. -/
def singleShare [DecidableEq ι] (l : ι) (j : Fin n) (v : BitVec k) : ι → Fin n → BitVec k :=
  fun l' j' => if l' = l ∧ j' = j then v else 0

/-- The shares of the input `l` that a simulator needs. The share `j` is in this set if some value of
this share alone has an effect that no random value cancels. -/
def neededShares [DecidableEq ι] [Fintype P]
    (obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k) (l : ι) : Finset (Fin n) :=
  Finset.univ.filter fun j => ¬ ∀ v : BitVec k, ∃ r : Fin m → BitVec k, ∀ p,
    obs (singleShare l j v) r p = obs (fun _ _ => 0) (fun _ => 0) p

private theorem cancel_three (a b : BitVec k) : a ^^^ b ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self]
  exact BitVec.xor_zero

/-- A simulator needs each share of `neededShares`. This direction holds for each observation, also if
it is not XOR-affine. -/
theorem neededShares_subset [DecidableEq ι] [Fintype P]
    {obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k} {S : ι → Finset (Fin n)}
    (h : Simulatable obs S) (l : ι) : neededShares obs l ⊆ S l := by
  intro j hj
  by_contra hS
  refine (Finset.mem_filter.mp hj).2 fun v => ?_
  obtain ⟨e, he⟩ := (h (fun _ _ => 0) (singleShare l j v) (fun l' j' hj' => by
    have hne : ¬ (l' = l ∧ j' = j) := by
      rintro ⟨rfl, rfl⟩
      exact hS hj'
    simp [singleShare, hne])).exists_equiv
  exact ⟨e fun _ => 0, fun p => congrFun (he fun _ => 0) p⟩

/-- **The least simulation set of an XOR-affine observation.** The observation is simulatable from the
shares in `S` if and only if `S` contains the needed shares. -/
theorem simulatable_iff_neededShares [DecidableEq ι] [Fintype ι] [Fintype P]
    {obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k} (hobs : IsXorAffineObs obs)
    (S : ι → Finset (Fin n)) : Simulatable obs S ↔ ∀ l, neededShares obs l ⊆ S l := by
  refine ⟨fun h l => neededShares_subset h l, fun h x x' hx => ?_⟩
  let D : ι → Fin n → BitVec k := fun l j => x l j ^^^ x' l j
  -- The randomness cancels the change `D`: add the shares one at a time.
  have step : ∀ s : Finset (ι × Fin n), ∃ δ : Fin m → BitVec k, ∀ p,
      obs (fun l j => if (l, j) ∈ s then D l j else 0) δ p =
        obs (fun _ _ => 0) (fun _ => 0) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun p => by simp⟩
    | insert a s ha ih =>
      obtain ⟨δ, hδ⟩ := ih
      obtain ⟨δ', hδ'⟩ : ∃ δ' : Fin m → BitVec k, ∀ p,
          obs (singleShare a.1 a.2 (D a.1 a.2)) δ' p = obs (fun _ _ => 0) (fun _ => 0) p := by
        by_cases hS : a.2 ∈ S a.1
        · have hD : D a.1 a.2 = 0 := by
            change x a.1 a.2 ^^^ x' a.1 a.2 = 0
            rw [hx a.1 a.2 hS]
            exact BitVec.xor_self
          refine ⟨fun _ => 0, fun p => ?_⟩
          have e : singleShare a.1 a.2 (D a.1 a.2) = fun _ _ => 0 := by
            funext l j
            simp [singleShare, hD]
          rw [e]
        · have hN : a.2 ∉ neededShares obs a.1 := fun hN => hS (h a.1 hN)
          simp only [neededShares, Finset.mem_filter, Finset.mem_univ, true_and,
            Classical.not_not] at hN
          exact hN _
      refine ⟨fun q => δ q ^^^ δ' q, fun p => ?_⟩
      have e : (fun l j => if (l, j) ∈ insert a s then D l j else 0) =
          fun l j => (if (l, j) ∈ s then D l j else 0) ^^^
            singleShare a.1 a.2 (D a.1 a.2) l j := by
        funext l j
        by_cases hlj : (l, j) = a
        · subst hlj
          simp [singleShare, ha]
        · have hne : ¬ (l = a.1 ∧ j = a.2) := fun ⟨h1, h2⟩ => hlj (Prod.ext h1 h2)
          simp [singleShare, hlj, hne]
      rw [e, hobs, hδ, hδ', BitVec.xor_self]
      exact BitVec.zero_xor
  obtain ⟨δ, hδ⟩ := step Finset.univ
  simp only [Finset.mem_univ, ite_true] at hδ
  refine sameDist_of_equiv (xorShift δ) fun r => funext fun p => ?_
  have e := hobs x D r δ p
  have hxD : (fun l j => x l j ^^^ D l j) = x' := by
    funext l j
    change x l j ^^^ (x l j ^^^ x' l j) = x' l j
    rw [← BitVec.xor_assoc, BitVec.xor_self]
    exact BitVec.zero_xor
  rw [hδ p, cancel_three, hxD] at e
  exact e

/-- **Strong non-interference as a condition on the needed shares.** Let each wire of the gadget be
XOR-affine in the shares and the random words together. The gadget is `t`-SNI if and only if, for all
probes `P` and output shares `O` with `|P| + |O| ≤ t`, a simulator needs at most `|P|` shares of each
input. -/
theorem isSNI_iff_neededShares {κ W : Type*} {nO : ℕ} [DecidableEq ι] [Fintype ι] [DecidableEq W]
    {G : Gadget ι κ n nO (BitVec k) (Fin m → BitVec k) W}
    (hG : IsXorAffineObs fun x r (w : W) => G.wire w x r) (t : ℕ) :
    IsSNI G t ↔ ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
      ∀ l, (neededShares (G.obs (P ∪ G.outWires O)) l).card ≤ P.card := by
  have affine : ∀ Q : Finset W, IsXorAffineObs (G.obs Q) := fun Q x x' r r' w => hG x x' r r' w.1
  constructor
  · intro h P O hPO l
    obtain ⟨S, hS, hsim⟩ := h P O hPO
    exact (Finset.card_le_card (neededShares_subset hsim l)).trans (hS l)
  · intro h P O hPO
    exact ⟨neededShares (G.obs (P ∪ G.outWires O)), h P O hPO,
      (simulatable_iff_neededShares (affine _) _).mpr fun _ => Finset.Subset.refl _⟩

/-! ### Circuits -/

/-- An XOR-affine word operation is XOR-affine in all its arguments together. -/
theorem wordInterp_xorAffine (op : WordOp k) (h : op.IsXorAffine = true)
    (a b c : Fin ((wordSignature k).Arity op) → BitVec k) :
    wordInterp k op (fun i => a i ^^^ b i ^^^ c i) =
      wordInterp k op a ^^^ wordInterp k op b ^^^ wordInterp k op c := by
  cases op with
  | const v =>
    change v = v ^^^ v ^^^ v
    rw [cancel_three]
  | not =>
    change ~~~(a 0 ^^^ b 0 ^^^ c 0) = ~~~(a 0) ^^^ ~~~(b 0) ^^^ ~~~(c 0)
    ext i hi
    simp only [BitVec.getElem_not, BitVec.getElem_xor]
    cases (a 0)[i] <;> cases (b 0)[i] <;> cases (c 0)[i] <;> rfl
  | shl s =>
    change (a 0 ^^^ b 0 ^^^ c 0) <<< s = (a 0 <<< s) ^^^ (b 0 <<< s) ^^^ (c 0 <<< s)
    rw [BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_xor_distrib]
  | shr s =>
    change (a 0 ^^^ b 0 ^^^ c 0) >>> s = (a 0 >>> s) ^^^ (b 0 >>> s) ^^^ (c 0 >>> s)
    rw [BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib]
  | xor =>
    change (a 0 ^^^ b 0 ^^^ c 0) ^^^ (a 1 ^^^ b 1 ^^^ c 1) =
      (a 0 ^^^ a 1) ^^^ (b 0 ^^^ b 1) ^^^ (c 0 ^^^ c 1)
    ac_rfl
  | _ => exact absurd h (by simp [WordOp.IsXorAffine])

private theorem trace_xorAffine {N g : ℕ} (p : Program (wordSignature k) N g)
    (hp : countOps p (fun op => !op.IsXorAffine) = 0) (a b c : Fin N → BitVec k) (w : Wire N g) :
    p.trace (wordInterp k) (fun i => a i ^^^ b i ^^^ c i) w =
      p.trace (wordInterp k) a w ^^^ p.trace (wordInterp k) b w ^^^ p.trace (wordInterp k) c w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g q line ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at hp
    have hop : line.op.IsXorAffine = true := by
      by_contra h
      simp [h] at hp
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have last : ∀ v, (q.gate line).trace (wordInterp k) v (.gate (Fin.last g)) =
            wordInterp k line.op fun i => q.trace (wordInterp k) v (line.wires i) := by
          intro v
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
          rfl
        rw [last, last, last, last]
        refine (congrArg (wordInterp k line.op) (funext fun i => ih hp.1 (line.wires i))).trans ?_
        exact wordInterp_xorAffine line.op hop _ _ _
      · have e := fun v => Program.trace_gate_castSucc q line (wordInterp k) v (.gate j)
        have h := ih hp.1 (.gate j)
        rw [← e, ← e, ← e, ← e] at h
        exact h

/-- Each wire of a circuit with XOR-affine gates is XOR-affine in the shares and the random words
together. The hypothesis says that the circuit has no other gate. -/
theorem MaskedCircuit.isXorAffineObs {κ : Type*} {nO : ℕ}
    (c : MaskedCircuit (wordSignature k) ι κ n nO) (hc : c.xorNonlinearCount = 0) :
    IsXorAffineObs fun x r (w : Option (Wire c.inputCount c.size)) =>
      (c.toGadget (wordInterp k)).wire w x r := by
  intro x x' r r' w
  cases w with
  | none =>
    change (0 : BitVec k) = 0 ^^^ 0 ^^^ 0
    rw [cancel_three]
  | some w =>
    refine Eq.trans ?_ (trace_xorAffine c.program hc (c.inputVec x r) (c.inputVec x' r')
      (c.inputVec (fun _ _ => 0) (fun _ => 0)) w)
    refine congrArg (fun v => c.program.trace (wordInterp k) v w) (funext fun i => ?_)
    simp only [MaskedCircuit.inputVec]
    cases c.src i <;> exact BitVec.xor_zero.symm

/-- **Strong non-interference of a circuit with XOR-affine gates.** The circuit is over
`wordSignature k`, and it has no gate that is not XOR-affine. It is `t`-SNI if and only if, for all
probes `P` and output shares `O` with `|P| + |O| ≤ t`, a simulator needs at most `|P|` shares of each
input. -/
theorem MaskedCircuit.isSNI_iff_neededShares {κ : Type*} {nO : ℕ} [DecidableEq ι] [Fintype ι]
    (c : MaskedCircuit (wordSignature k) ι κ n nO) (hc : c.xorNonlinearCount = 0) (t : ℕ) :
    IsSNI (c.toGadget (wordInterp k)) t ↔
      ∀ (P : Finset (Option (Wire c.inputCount c.size))) (O : Finset (κ × Fin nO)),
        P.card + O.card ≤ t → ∀ l,
          (neededShares ((c.toGadget (wordInterp k)).obs
            (P ∪ (c.toGadget (wordInterp k)).outWires O)) l).card ≤ P.card :=
  Masking.isSNI_iff_neededShares (c.isXorAffineObs hc) t

end Masking
