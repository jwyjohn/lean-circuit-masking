/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Netlist
public import Masking.Explore.Refresh4.WidthTwo

/-!
# Masks that a circuit computes before it reads the shares

Some refresh circuits compute all masks from the random words only. Then they add each mask to its
share. A device can do the computation of the masks before it gets the shares.

## Main definitions

* `Masking.MaskedCircuit.usesShares c w`: the wire `w` is an input share, or a gate on a path from an
  input share to `w` exists. This is a property of the connections of the gates. It is not a property
  of the value: `x ⊕ x` uses the share `x`.
* `Masking.PrecomputesMasks c I`: for each output share `j` there is a wire that does not use the
  shares, and the output share `j` is the input share `j` plus this wire.

## Main statements

* `Masking.not_isSNI_of_precomputesMasks`: for words of two bits, arbitrary gates with at most two
  inputs, and at most three random words, a correct refresh of four shares with this property is not
  3-SNI.
* `Masking.Netlist.usesShares_eq_false`: a check on a list of gates that shows that wires do not use the
  shares.

The gadget `Masking.wideRefresh` has this property for each word size, and it is 3-SNI for `k ≥ 3`.
The gadget `Masking.fourRefresh` is 3-SNI for `k ≥ 2`. The value of its last mask is a function of the
random words, but the gates that compute this mask use the shares.

## The proof

By `Masking.WidthTwo.Shiftable.exists_component`, each wire that does not use the shares is a function
of one of six components. Three random words use at most three components. Thus one of the four masks is
a component `j` that no random word uses. A gate with two inputs that use the components `a` and `b`
cannot give the component `j`, because the components `j`, `a`, `b` are independent.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The dependencies of the gates -/

section Uses

variable {σ : Signature.{0}}

/-- The rule of the dependency analysis: a gate uses the shares if one of its arguments uses the
shares. -/
def usesInterp (σ : Signature.{0}) : Interpretation σ Bool :=
  fun _ a => decide (∃ i, a i = true)

/-- The wire `w` uses an input share, by the connections of the gates. -/
def MaskedCircuit.usesShares {ι κ : Type*} {nI nO : ℕ} (c : MaskedCircuit σ ι κ nI nO)
    (w : Wire c.inputCount c.size) : Bool :=
  c.program.trace (usesInterp σ) (fun a => (c.src a).isLeft) w

private theorem trace_gate_last {N g : ℕ} {V : Type*} (I : Interpretation σ V) (q : Program σ N g)
    (line : Line σ N g) (v : Fin N → V) :
    (q.gate line).trace I v (.gate (Fin.last g)) = I line.op fun i => q.trace I v (line.wires i) := by
  simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
  rfl

private theorem usesInterp_eq_false {op : σ.Op} {a : Fin (σ.Arity op) → Bool} :
    usesInterp σ op a = false ↔ ∀ i, a i = false := by
  simp [usesInterp]

/-- The value of a wire that does not use some inputs does not change if these inputs change. -/
theorem trace_congr_of_uses {N g : ℕ} {V : Type*} (I : Interpretation σ V) (p : Program σ N g)
    (b : Fin N → Bool) (v v' : Fin N → V) (hv : ∀ a, b a = false → v a = v' a) (w : Wire N g)
    (hw : p.trace (usesInterp σ) b w = false) : p.trace I v w = p.trace I v' w := by
  induction p with
  | empty =>
    cases w with
    | input a => exact hv a hw
    | gate j => exact j.elim0
  | @gate g q line ih =>
    cases w with
    | input a => exact hv a hw
    | gate j =>
      revert hw
      refine Fin.lastCases (fun hw => ?_) (fun j hw => ?_) j
      · rw [trace_gate_last, usesInterp_eq_false] at hw
        rw [trace_gate_last, trace_gate_last]
        exact congrArg (I line.op) (funext fun i => ih _ (hw i))
      · have e := fun v => Program.trace_gate_castSucc q line I v (.gate j)
        have e' := Program.trace_gate_castSucc q line (usesInterp σ) b (.gate j)
        exact (e v).trans ((ih _ (e'.symm.trans hw)).trans (e v').symm)

/-- The circuit computes the masks before it reads the shares: each output share is the input share
with the same index plus a wire that does not use the shares. -/
def PrecomputesMasks {k n : ℕ} (c : MaskedCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ (BitVec k)) : Prop :=
  ∃ m : Fin n → Wire c.inputCount c.size, (∀ j, c.usesShares (m j) = false) ∧
    ∀ x r j, (c.toGadget I).output x r 0 j = x 0 j ^^^ (c.toGadget I).wire (some (m j)) x r

end Uses

/-! ### Words of two bits -/

namespace WidthTwo

variable {σ : Signature.{0}}

private theorem two_values {n : ℕ} (hn : n ≤ 2) {j : Fin 6} (κ : Fin n → Fin 6) (hκ : ∀ i, κ i ≠ j) :
    ∃ a b, j ≠ a ∧ j ≠ b ∧ ∀ i, κ i = a ∨ κ i = b := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 6, j ≠ d := (by decide : ∀ j : Fin 6, ∃ d : Fin 6, j ≠ d) j
  match n, hn with
  | 0, _ => exact ⟨d, d, hd, hd, fun i => i.elim0⟩
  | 1, _ => exact ⟨κ 0, κ 0, (hκ 0).symm, (hκ 0).symm, fun i => .inl (by rw [Subsingleton.elim i 0])⟩
  | 2, _ =>
    refine ⟨κ 0, κ 1, (hκ 0).symm, (hκ 1).symm, fun i => ?_⟩
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl

/-- The gates of a program cannot give the component `j`. The hypothesis `rigid` says that each wire
without a dependency on the marked inputs is a function of one component. -/
private theorem component_of_program {N g : ℕ} (I : Interpretation σ (BitVec 2))
    (harity : ∀ op, σ.Arity op ≤ 2) (b : Fin N → Bool) (inp : Point → Fin N → BitVec 2) (j : Fin 6)
    (hinp : ∀ a, b a = false → ∃ c, c ≠ j ∧ ∀ u v, component c u = component c v → inp u a = inp v a)
    (p : Program σ N g)
    (rigid : ∀ w, p.trace (usesInterp σ) b w = false →
      ∃ c, ∀ u v, component c u = component c v → p.trace I (inp u) w = p.trace I (inp v) w) :
    ∀ w, p.trace (usesInterp σ) b w = false →
      ∃ c, c ≠ j ∧ ∀ u v, component c u = component c v → p.trace I (inp u) w = p.trace I (inp v) w := by
  induction p with
  | empty =>
    intro w hw
    cases w with
    | input a => exact hinp a hw
    | gate i => exact i.elim0
  | @gate g q line ih =>
    have old := ih fun w hw => by
      simpa only [Program.trace_gate_castSucc] using
        rigid w.castSucc (by simpa only [Program.trace_gate_castSucc] using hw)
    intro w hw
    cases w with
    | input a => exact hinp a hw
    | gate i =>
      revert hw
      refine Fin.lastCases (fun hw => ?_) (fun i hw => ?_) i
      · obtain ⟨c, hc⟩ := rigid _ hw
        by_cases hcj : c = j
        · subst hcj
          rw [trace_gate_last, usesInterp_eq_false] at hw
          choose κ hκ hdep using fun i => old _ (hw i)
          obtain ⟨a, a', ha, ha', hκa⟩ := two_values (harity line.op) κ hκ
          -- The gate is a function of the components `a` and `a'`, and of the component `c`.
          refine ⟨a, ha.symm, fun u v _ => ?_⟩
          obtain ⟨z, z1, z2, z3⟩ := exists_point ha ha' u v
          refine (hc _ _ z1).symm.trans ?_
          rw [trace_gate_last, trace_gate_last]
          refine congrArg (I line.op) (funext fun i => hdep i _ _ ?_)
          rcases hκa i with h | h <;> rw [h] <;> assumption
        · exact ⟨c, hcj, hc⟩
      · have e := fun (V : Type) (I : Interpretation σ V) v =>
          Program.trace_gate_castSucc q line I v (.gate i)
        obtain ⟨c, hc, h⟩ := old _ ((e _ _ b).symm.trans hw)
        exact ⟨c, hc, fun u v huv => (e _ I _).trans ((h u v huv).trans (e _ I _).symm)⟩

end WidthTwo

open WidthTwo in
/-- **Words of two bits: no refresh with masks that are computed before the shares.**
Let each gate have at most two inputs and compute an arbitrary function on words of two bits. Let a
circuit with at most three random words compute the masks before it reads the shares. Then it is not a
correct 3-SNI refresh of four Boolean shares. -/
theorem not_isSNI_of_precomputesMasks {σ : Signature.{0}} (I : Interpretation σ (BitVec 2))
    (harity : ∀ op, σ.Arity op ≤ 2) (c : MaskedCircuit σ (Fin 1) (Fin 1) 4 4)
    (hr : c.randCount ≤ 3) (hP : PrecomputesMasks c I)
    (hI : Implements (c.toGadget I) (xorEncoding 4 2) (xorEncoding 4 2) (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget I) 3 := by
  classical
  intro hS
  obtain ⟨m, hm, hout⟩ := hP
  let G := c.toGadget I
  let x₀ : Fin 1 → Fin 4 → BitVec 2 := fun _ _ => 0
  -- The value of a wire that does not use the shares.
  let val : Wire c.inputCount c.size → (Fin c.randCount → BitVec 2) → BitVec 2 :=
    fun w r => G.wire (some w) x₀ r
  have hval : ∀ w, c.usesShares w = false → ∀ x r, G.wire (some w) x r = val w r := by
    intro w hw x r
    refine trace_congr_of_uses I c.program _ _ _ (fun a ha => ?_) w hw
    simp only [MaskedCircuit.inputVec]
    cases h : c.src a with
    | inl p => simp [h] at ha
    | inr q => rfl
  let t : Fin 4 → (Fin c.randCount → BitVec 2) → BitVec 2 := fun j => val (m j)
  have ht : ∀ x r j, G.output x r 0 j = x 0 j ^^^ t j r := fun x r j => by
    rw [hout, hval _ (hm j)]
  have hsum : ∀ r, t 0 r ^^^ t 1 r ^^^ t 2 r = t 3 r := by
    intro r
    have h := hI x₀ r 0
    change xorSum (G.output x₀ r 0) = xorSum (x₀ 0) at h
    rw [funext fun j => ht x₀ r j, xorSum_xor] at h
    have h' : xorSum (fun j => t j r) = 0 := (BitVec.xor_right_inj (xorSum (x₀ 0))).mp
      (h.trans BitVec.xor_zero.symm)
    simp only [xorSum_succ, xorSum_zero] at h'
    change t 0 r ^^^ (t 1 r ^^^ (t 2 r ^^^ (t 3 r ^^^ 0#2))) = 0 at h'
    rw [BitVec.xor_zero, ← BitVec.xor_assoc, ← BitVec.xor_assoc] at h'
    exact BitVec.xor_eq_zero_iff.mp h'
  -- A change of the shares gives a permutation of the random values.
  have change : ∀ (P : Finset (Option (Wire c.inputCount c.size))) (O : Finset (Fin 4)),
      P.card + O.card ≤ 3 → ∃ S : Finset (Fin 4), S.card ≤ P.card ∧
        ∀ D : Fin 4 → BitVec 2, (∀ i ∈ S, D i = 0) → ∃ e : (Fin c.randCount → BitVec 2) ≃ _, ∀ r,
          (∀ w, some w ∈ P → c.usesShares w = false → val w (e r) = val w r) ∧
            ∀ i ∈ O, t i (e r) = t i r ^^^ D i := by
    intro P O hPO
    obtain ⟨S, hSc, hsim⟩ := hS P (O.image fun j => (0, j)) (by
      have : (O.image fun j => ((0 : Fin 1), j)).card ≤ O.card := Finset.card_image_le
      omega)
    refine ⟨S 0, hSc 0, fun D hD => ?_⟩
    obtain ⟨e, he⟩ := (hsim x₀ (fun _ => D) (fun l j hj => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact (hD j hj).symm)).exists_equiv
    refine ⟨e, fun r => ⟨fun w hw hu => ?_, fun i hi => ?_⟩⟩
    · have h : G.wire (some w) (fun _ => D) (e r) = G.wire (some w) x₀ r :=
        congrFun (he r) ⟨some w, Finset.mem_union_left _ hw⟩
      rw [hval w hu, hval w hu] at h
      exact h
    · have h : G.output (fun _ => D) (e r) 0 i = G.output x₀ r 0 i :=
        congrFun (he r) ⟨G.out 0 i, Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun p : Fin 1 × Fin 4 => G.out p.1 p.2)
            (Finset.mem_image_of_mem (fun j => ((0 : Fin 1), j)) hi))⟩
      rw [ht, ht] at h
      change D i ^^^ t i (e r) = 0 ^^^ t i r at h
      rw [show (0 : BitVec 2) ^^^ t i r = t i r from BitVec.zero_xor] at h
      rw [← h, BitVec.xor_comm (D i), BitVec.xor_assoc, BitVec.xor_self]
      exact BitVec.xor_zero.symm
  -- The first three masks and the random words determine each other.
  let τ : (Fin c.randCount → BitVec 2) → Point := fun r i => t i.castSucc r
  have hτ : Function.Surjective τ := by
    intro u
    let r₀ : Fin c.randCount → BitVec 2 := fun _ => 0
    obtain ⟨S, hSc, h⟩ := change ∅ {0, 1, 2} (by rw [Finset.card_empty]; decide)
    obtain ⟨e, he⟩ := h (fun j => t j r₀ ^^^ (Fin.snoc u 0 : Fin 4 → BitVec 2) j) (fun i hi => by
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hSc)] at hi
      exact absurd hi (Finset.notMem_empty i))
    refine ⟨e r₀, funext fun i => ?_⟩
    have hi : i.castSucc ∈ ({0, 1, 2} : Finset (Fin 4)) := by
      revert i
      decide
    refine ((he r₀).2 _ hi).trans ?_
    rw [Fin.snoc_castSucc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hcard : Fintype.card (Fin c.randCount → BitVec 2) = Fintype.card Point := by
    refine le_antisymm ?_ (Fintype.card_le_of_surjective τ hτ)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos hr
  let E : (Fin c.randCount → BitVec 2) ≃ Point :=
    Equiv.ofBijective τ ((Fintype.bijective_iff_surjective_and_card τ).mpr ⟨hτ, hcard⟩)
  have hmask : ∀ i r, mask i (E r) = t i r := by
    intro i r
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => exact hsum r
  -- Each wire that does not use the shares is a function of one component.
  have rigid : ∀ w, c.usesShares w = false →
      ∃ a, ∀ u v, component a u = component a v → val w (E.symm u) = val w (E.symm v) := by
    intro w hw
    refine Shiftable.exists_component (F := fun u => val w (E.symm u)) fun i j => ?_
    obtain ⟨S, hSc, h⟩ := change {some w} {i, j} (by
      have : ({i, j} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_singleton]
      omega)
    obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp (by simpa using hSc)
    refine ⟨s, fun D hD => ?_⟩
    obtain ⟨e, he⟩ := h D fun i hi => by rw [Finset.mem_singleton.mp (hs hi), hD]
    refine ⟨E.symm.trans (e.trans E), fun u => ?_⟩
    obtain ⟨h1, h2⟩ := he (E.symm u)
    have eu : ∀ i, mask i u = t i (E.symm u) := fun i => by
      rw [← hmask, Equiv.apply_symm_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact h1 w (Finset.mem_singleton_self _) hw
    · simp only [Equiv.trans_apply]
      rw [hmask, eu]
      exact h2 i (by simp)
    · simp only [Equiv.trans_apply]
      rw [hmask, eu]
      exact h2 j (by simp)
  -- One mask is a component that no random word uses.
  have random : ∀ q, ∃ a, ∀ i, c.src i = .inr q → ∀ u v, component a u = component a v →
      E.symm u q = E.symm v q := by
    intro q
    by_cases hq : ∃ i, c.src i = .inr q
    · obtain ⟨i, hi⟩ := hq
      obtain ⟨a, ha⟩ := rigid (.input i) (by
        change (c.src i).isLeft = false
        rw [hi]
        rfl)
      refine ⟨a, fun _ _ u v huv => ?_⟩
      have h := ha u v huv
      have e : ∀ r, val (.input i) r = r q := fun r => c.toGadget_wire_input_rand I x₀ r i q hi
      rwa [e, e] at h
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hq⟩
  choose κ hκ using random
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ q, κ q ≠ Fin.castAdd 2 j := by
    by_contra hall
    push Not at hall
    choose q hq using hall
    have inj : Function.Injective q := fun a b h => by
      have e := (hq a).symm.trans ((congrArg κ h).trans (hq b))
      exact Fin.castAdd_injective 4 2 e
    have := Fintype.card_le_of_injective q inj
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega
  have hinp : ∀ i, (c.src i).isLeft = false → ∃ a, a ≠ Fin.castAdd 2 j ∧
      ∀ u v, component a u = component a v →
        c.inputVec x₀ (E.symm u) i = c.inputVec x₀ (E.symm v) i := by
    intro i hi
    cases h : c.src i with
    | inl p => simp [h] at hi
    | inr q =>
      refine ⟨κ q, hj q, fun u v huv => ?_⟩
      simp only [MaskedCircuit.inputVec, h]
      exact hκ q i h u v huv
  obtain ⟨a, haj, ha⟩ := component_of_program I harity _
    (fun u => c.inputVec x₀ (E.symm u)) (Fin.castAdd 2 j) hinp c.program (fun w hw => rigid w hw)
    (m j) (hm j)
  -- The mask `j` is a function of a different component. This is a contradiction.
  have hcomp : ∀ u, val (m j) (E.symm u) = component (Fin.castAdd 2 j) u := fun u =>
    (hmask j (E.symm u)).symm.trans (by rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨u, hu, hu', -⟩ := exists_component_eq (Fin.castAdd 2 j) a a haj.symm haj.symm 1
  obtain ⟨v, hv, hv', -⟩ := exists_component_eq (Fin.castAdd 2 j) a a haj.symm haj.symm 0
  have h := ha u v (hu'.trans hv'.symm)
  change val (m j) (E.symm u) = val (m j) (E.symm v) at h
  rw [hcomp, hcomp, hu, hv] at h
  exact absurd h (by decide)

/-! ### Circuits from a list of gates -/

namespace Netlist

open Word

variable {k n m N : ℕ}

/-- The set `C` of identifiers is closed: each gate in `C` has only arguments in `C`. The number `w`
is the identifier of the first gate. -/
def Closed (C : ℕ → Bool) : ℕ → List (Gate k) → Bool
  | _, [] => true
  | w, g :: gs => (!C w || g.2.all C) && Closed C (w + 1) gs

private def useAt (b : Fin N → Bool) (s : State k N) (a : WireId) : Bool :=
  (resolve N s.size a).elim false (s.program.trace (usesInterp _) b)

private theorem useAt_emitL (b : Fin N → Bool) (C : ℕ → Bool) (s : State k N) (op : WordOp k)
    (args : List WireId) (hl : args.length = (wordSignature k).Arity op)
    (ha : ∀ a ∈ args, a < N + s.size) (hs : ∀ a, C a = true → useAt b s a = false)
    (hC : C (N + s.size) = true → ∀ a ∈ args, C a = true) :
    ∀ a, C a = true → useAt b (emitL op args s).2 a = false := by
  have mem : ∀ i : Fin ((wordSignature k).Arity op), args.getD i.val 0 ∈ args := fun i => by
    have hi : i.val < args.length := hl.symm ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem hi
  have e : emitL op args s = emit op (fun i => args.getD i.val 0) s := by
    unfold emitL
    rw [ite_eq_left hl]
  rw [e]
  have hv := fun i => (resolve_isSome_iff N s.size _).mpr (ha _ (mem i))
  obtain ⟨hsize, -, hid⟩ := emit_size_of_wellFormed op (fun i => args.getD i.val 0) s
    (fun i => ha _ (mem i))
  intro a hCa
  rcases Nat.lt_trichotomy a (N + s.size) with h | h | h
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr h)
    obtain ⟨w', hw', eq⟩ := emit_trace_old (usesInterp _) op (fun i => args.getD i.val 0) s b a w hw
    have := hs a hCa
    rw [useAt, hw] at this
    rw [useAt, hw']
    exact eq.trans this
  · subst h
    obtain ⟨w', hw', eq⟩ := emit_trace_new (usesInterp _) op (fun i => args.getD i.val 0) s b
      (fun i => (resolve N s.size (args.getD i.val 0)).get (hv i))
      (fun i => (Option.some_get _).symm)
    rw [hid] at hw'
    rw [useAt, hw']
    refine eq.trans (usesInterp_eq_false.mpr fun i => ?_)
    have := hs _ (hC hCa _ (mem i))
    rw [useAt, ← Option.some_get (hv i)] at this
    exact this
  · have hn : resolve N (emit op (fun i => args.getD i.val 0) s).2.size a = none := by
      rw [← Option.not_isSome_iff_eq_none, resolve_isSome_iff, hsize]
      exact Nat.not_lt.mpr h
    rw [useAt, hn]
    rfl

private theorem useAt_emitAll (b : Fin N → Bool) (C : ℕ → Bool) (gates : List (Gate k))
    (s : State k N) (h : Ok (N + s.size) gates = true) (hc : Closed C (N + s.size) gates = true)
    (hs : ∀ a, C a = true → useAt b s a = false) :
    ∀ a, C a = true → useAt b (emitAll gates s).2 a = false := by
  induction gates generalizing s with
  | nil => exact hs
  | cons g gs ih =>
    simp only [Ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    simp only [Closed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
    obtain ⟨⟨hl, ha⟩, hgs⟩ := h
    obtain ⟨t, et, ht, -⟩ := run_emitL s g.1 g.2 hl ha
    have hsize : N + s.size + 1 = N + (emitL g.1 g.2 s).2.size := by
      rw [et, ht.size, Nat.add_assoc]
    change ∀ a, C a = true → useAt b (emitAll gs (emitL g.1 g.2 s).2).2 a = false
    refine ih _ (hsize ▸ hgs) (hsize ▸ hc.2) (useAt_emitL b C s g.1 g.2 hl ha hs fun hw => ?_)
    rcases hc.1 with h | h
    · rw [h] at hw
      exact absurd hw (by decide)
    · exact h

/-- **A check for wires that do not use the shares.** Let the set `C` be closed, and let it contain no
input share. Then the wires in `C` do not use the shares. -/
theorem usesShares_eq_false {gates : List (Gate k)} {outs : List WireId} (C : ℕ → Bool)
    (h : Ok (1 * n + m) gates = true) (hc : Closed C (1 * n + m) gates = true)
    (hC : ∀ i < n, C i = false) (w : Wire (1 * n + m) (circuit n m k gates outs).size)
    (hw : C (Wire.toId w) = true) : (circuit n m k gates outs).usesShares w = false := by
  let b : Fin (1 * n + m) → Bool := fun a => (stdSrc 1 n m a).isLeft
  let s : State k (1 * n + m) :=
    { BuildState.empty (wordSignature k) (1 * n + m) with nextRand := 0 + m }
  have start : ∀ a, C a = true → useAt b s a = false := by
    intro a ha
    rcases Nat.lt_or_ge a (1 * n + m) with hlt | hge
    · have hn : ¬ a < n := fun hn => by rw [hC a hn] at ha; exact absurd ha (by decide)
      have hr : resolve (1 * n + m) s.size a = some (.input ⟨a, hlt⟩) := dite_eq_left hlt
      have hq : a - n < m := by omega
      have ea : 1 * n + (a - n) = a := by omega
      have e := stdSrc_randId 1 n m ⟨a - n, hq⟩ (ea.trans_lt hlt)
      rw [useAt, hr]
      change (stdSrc 1 n m ⟨a, hlt⟩).isLeft = false
      rw [show (⟨a, hlt⟩ : Fin (1 * n + m)) = ⟨randId 1 n (a - n), ea.trans_lt hlt⟩ from
        Fin.ext ea.symm, e]
      rfl
    · have hr : resolve (1 * n + m) s.size a = none := by
        rw [← Option.not_isSome_iff_eq_none, resolve_isSome_iff]
        change ¬ a < 1 * n + m + 0
        omega
      rw [useAt, hr]
      rfl
  have all := useAt_emitAll b C gates s h hc start (Wire.toId w) hw
  change (resolve (1 * n + m) (circuit n m k gates outs).size (Wire.toId w)).elim false
    ((circuit n m k gates outs).program.trace (usesInterp _) b) = false at all
  rw [resolve_toId] at all
  exact all

/-- Each identifier in the correct range is the identifier of a wire. -/
theorem exists_wire {gates : List (Gate k)} {outs : List WireId} (h : Ok (1 * n + m) gates = true)
    {a : ℕ} (ha : a < 1 * n + m + gates.length) :
    ∃ w : Wire (1 * n + m) (circuit n m k gates outs).size, Wire.toId w = a := by
  rw [← size_eq (outs := outs) h] at ha
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr ha)
  exact ⟨w, toId_of_resolve hw⟩

end Netlist

end Masking
