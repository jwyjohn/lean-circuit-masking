/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.GoubinExact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The failure function of the strongly non-interfering variant of Goubin's conversion

The circuit `goubinSNI k` is Coron's variant of `goubinB2A k`. It first refreshes the two input
shares. It has 13 wires.

## The wires

The input shares are `x₀` and `x₁`, and the random values are `t` and `r`. Let `a = x₀ ⊕ t`,
`b = x₁ ⊕ t`, and `w = r ⊕ b`. This file numbers the wires with `Fin 10 ⊕ Fin 3`:

* The ten inner wires have the values `Masking.GoubinExact.val a b w`. These are the values of the
  ten wires of `goubinB2A` for the input shares `a`, `b` and the random value `w`.
* The three outer wires have the values `x₀ = a ⊕ t`, `x₁ = b ⊕ t`, and `t`.

The output shares are the inner wires 1 and 9, as in `goubinB2A`.

## The method

The value `t` is uniform, and it is independent of the inner wires. Thus one outer wire gives no
information. The wires `x₀` and `t` give `a`, the wires `x₁` and `t` give `b`, and the wires `x₀`
and `x₁` give the secret. Thus a set of wires of `goubinSNI` fails exactly if a related set of
wires of `goubinB2A` fails (`Masking.GoubinExact.sniFails_iff`). This is correct for each word
size.

## Main statements

* `Masking.goubinSNI_failureFn_eq`: for `k ≥ 1`, a formula for the failure function of
  `goubinSNI k` with failure functions of `goubinB2A k`.
* `Masking.goubinB2A_failureFn_le_goubinSNI`, `Masking.goubinB2A_failureFn_lt_goubinSNI`: when all
  wires can leak, `goubinSNI k` has the larger failure function for the secret, for each `k ≥ 1`.
  The second theorem is strict, for `0 < p < 1`.
* `Masking.goubinB2A_failureFn_lt_goubinSNI_of_not_out`: the same comparison when the output wires
  of the two circuits do not leak.
* `Masking.goubinSNI_failureCoeff`, `Masking.goubinSNI_failureFn`: the failure coefficients and the
  failure function of `goubinSNI k`, for `k ≥ 3`. They do not depend on `k`.
* `Masking.goubinSNI_isRPC`: a bound for composability with `t = 1`. For `p < 1` this bound is
  smaller than one. The gadget `goubinB2A k` has no such bound for `k ≥ 2`
  (`Masking.goubinB2A_isRPC_one_le`).

## Implementation notes

The comparison is for equal conventions, and the additional wires of `goubinSNI` can leak. It says
nothing about a composition with other gadgets. There, `goubinSNI` has the advantage of the last
theorem.

The proof of the values of the wires repeats a private proof of `Masking.Gadgets.Goubin`.
-/

@[expose] public section

namespace Masking

open Finset Cslib.Circuits

variable {k : ℕ}

namespace GoubinExact

/-! ### The values of the wires -/

/-- The values of the wires for the refreshed shares `a`, `b` and for the values `w` and `t`. -/
def sniVal (a b w t : BitVec k) : Fin 10 ⊕ Fin 3 → BitVec k :=
  Sum.elim (val a b w) ![a ^^^ t, b ^^^ t, t]

/-- The identifiers of the wires in the program. -/
def sniId : Fin 10 ⊕ Fin 3 ↪ Fin 13 where
  toFun := Sum.elim ![4, 5, 6, 7, 8, 9, 3, 10, 11, 12] ![0, 1, 2]
  inj' := by decide

/-- The wires of the circuit. -/
def sniWire (k : ℕ) :
    Fin 10 ⊕ Fin 3 ↪ Option (Wire (goubinSNI k).inputCount (goubinSNI k).size) :=
  sniId.trans (goubinSNI k).wireOfId

/-- The 13 wires are all wires of the program. -/
theorem map_sniWire (k : ℕ) :
    ((univ : Finset (Fin 10)).disjSum (univ : Finset (Fin 3))).map (sniWire k) =
      (goubinSNI k).wires := by
  have h : ((univ : Finset (Fin 10)).disjSum (univ : Finset (Fin 3))).map sniId = univ := by
    decide
  exact (map_map sniId (goubinSNI k).wireOfId _).symm.trans
    ((congrArg (map (goubinSNI k).wireOfId) h).trans (goubinSNI k).map_wireOfId)

open Word (inputs)

private theorem sniValues (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 2 → BitVec k) :
    let a := x 0 0 ^^^ ρ 0
    let b := x 0 1 ^^^ ρ 0
    let w := ρ 1 ^^^ b
    Values (goubinSNIBody k).run'.2 (inputs x ρ)
      [x 0 0, x 0 1, ρ 0, ρ 1, a, b, w, a ^^^ w, goubinPhi a w, a ^^^ goubinPhi a w,
       a ^^^ ρ 1, goubinPhi a (ρ 1), a ^^^ goubinPhi a w ^^^ goubinPhi a (ρ 1)] := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 4)).2
  have h : Values s (inputs x ρ) [x 0 0, x 0 1, ρ 0, ρ 1] := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases hi' with rfl | rfl | rfl | rfl
    · exact Word.valAt_share s x ρ 0 0
    · exact Word.valAt_share s x ρ 0 1
    · exact Word.valAt_rand s x ρ 0
    · exact Word.valAt_rand s x ρ 1
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .xor [1, 2] rfl (by simp)
  have h' : Values (freshRand 2 (Word.xor (k := k) 1 2 (Word.xor 0 2 s).2).2).2
      (inputs x ρ) [x 0 0, x 0 1, ρ 0, ρ 1, x 0 0 ^^^ ρ 0, x 0 1 ^^^ ρ 0] :=
    ⟨rfl, h.get⟩
  have h := h'.gate .xor [3, 5] rfl (by simp)
  have h := h.gate .xor [4, 6] rfl (by simp)
  have h := h.gate .sub [7, 6] rfl (by simp)
  have h := h.gate .xor [4, 8] rfl (by simp)
  have h := h.gate .xor [4, 3] rfl (by simp)
  have h := h.gate .sub [10, 3] rfl (by simp)
  exact h.gate .xor [9, 11] rfl (by simp)

private theorem xor_xor_self (u v : BitVec k) : u ^^^ v ^^^ v = u := by
  rw [BitVec.xor_assoc]
  simp

/-- The value of a wire of the circuit. -/
theorem sniWire_eq (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 2 → BitVec k) (i : Fin 10 ⊕ Fin 3) :
    ((goubinSNI k).toGadget (wordInterp k)).wire (sniWire k i) x ρ =
      sniVal (x 0 0 ^^^ ρ 0) (x 0 1 ^^^ ρ 0) (ρ 1 ^^^ (x 0 1 ^^^ ρ 0)) (ρ 0) i := by
  refine (Word.wire_val (o := 2) (goubinSNIBody k) x ρ (sniId i).val).trans ?_
  rw [(sniValues x ρ).get (sniId i).val (sniId i).isLt]
  have hr := (xor_xor_self (ρ 1) (x 0 1 ^^^ ρ 0)).symm
  rcases i with i | i
  · fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact BitVec.xor_comm _ _
    · exact hr
    · exact congrArg (x 0 0 ^^^ ρ 0 ^^^ ·) hr
    · exact congrArg (goubinPhi (x 0 0 ^^^ ρ 0)) hr
    · refine (BitVec.xor_comm _ _).trans ?_
      exact congrArg₂ (· ^^^ ·) (congrArg (goubinPhi (x 0 0 ^^^ ρ 0)) hr) (BitVec.xor_comm _ _)
  · fin_cases i
    · exact (xor_xor_self (x 0 0) (ρ 0)).symm
    · exact (xor_xor_self (x 0 1) (ρ 0)).symm
    · rfl

/-! ### Failure sets as sets of wire numbers -/

/-- The distribution of the values on the wires `P` depends on the secret. The sample is
`((b, w), t)`. -/
def SniFails (k : ℕ) (P : Finset (Fin 10 ⊕ Fin 3)) : Prop :=
  ∃ s s' : BitVec k,
    ¬ SameDist
      (fun (q : (BitVec k × BitVec k) × BitVec k) (i : P) =>
        sniVal (s ^^^ q.1.1) q.1.1 q.1.2 q.2 i.1)
      (fun (q : (BitVec k × BitVec k) × BitVec k) (i : P) =>
        sniVal (s' ^^^ q.1.1) q.1.1 q.1.2 q.2 i.1)

/-- A finite check decides if a set of wire numbers is a failure set, for a concrete word
size. -/
instance SniFails.decidable (k : ℕ) : DecidablePred (SniFails k) := fun P => by
  unfold SniFails
  infer_instance

/-- The samples `((b, w), t)` are the samples of the circuit for the secret `s`. -/
private def sniSamples (s : Fin 1 → BitVec k) : ((BitVec k × BitVec k) × BitVec k) ≃
    (((i : Fin 1) → (xorEncoding 2 k).Sharing (s i)) ×
      (Fin (goubinSNI k).randCount → BitVec k)) where
  toFun q := (fun i => ⟨![s i ^^^ q.1.1 ^^^ q.2, q.1.1 ^^^ q.2], by
    change xorSum _ = s i
    rw [xorSum_two]
    change s i ^^^ q.1.1 ^^^ q.2 ^^^ (q.1.1 ^^^ q.2) = s i
    rw [BitVec.xor_assoc (s i), xor_xor_self]⟩, (![q.2, q.1.2 ^^^ q.1.1] : Fin 2 → BitVec k))
  invFun p := (((p.1 0).1 1 ^^^ p.2 (0 : Fin 2),
    p.2 (1 : Fin 2) ^^^ ((p.1 0).1 1 ^^^ p.2 (0 : Fin 2))), p.2 (0 : Fin 2))
  left_inv q := by
    obtain ⟨⟨b, w⟩, t⟩ := q
    change ((b ^^^ t ^^^ t, w ^^^ b ^^^ (b ^^^ t ^^^ t)), t) = ((b, w), t)
    rw [xor_xor_self, xor_xor_self]
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun (i : Fin 2) => ?_)
    · rw [Subsingleton.elim i 0]
      have h : (p.1 0).1 0 ^^^ (p.1 0).1 1 = s 0 := (xorSum_two _).symm.trans (p.1 0).2
      funext j
      match j with
      | 0 =>
        change s 0 ^^^ ((p.1 0).1 1 ^^^ p.2 (0 : Fin 2)) ^^^ p.2 (0 : Fin 2) = (p.1 0).1 0
        rw [BitVec.xor_assoc, xor_xor_self]
        exact (congrArg (· ^^^ (p.1 0).1 1) h).symm.trans (xor_xor_self _ _)
      | 1 => exact xor_xor_self _ _
    · match i with
      | 0 => rfl
      | 1 => exact xor_xor_self _ _

/-- The failure sets of the circuit are the failure sets of the table of values. -/
theorem isFailureSet_map_sniWire (P : Finset (Fin 10 ⊕ Fin 3)) :
    IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (P.map (sniWire k)) ↔ SniFails k P := by
  refine (isFailureSet_map_iff (sniWire k) sniSamples
    (fun s q i => sniVal (s 0 ^^^ q.1.1) q.1.1 q.1.2 q.2 i) (fun s q i => ?_) P).trans ⟨?_, ?_⟩
  · refine (sniWire_eq _ _ i).trans ?_
    change sniVal (s 0 ^^^ q.1.1 ^^^ q.2 ^^^ q.2) (q.1.1 ^^^ q.2 ^^^ q.2)
      (q.1.2 ^^^ q.1.1 ^^^ (q.1.1 ^^^ q.2 ^^^ q.2)) q.2 i = _
    rw [xor_xor_self, xor_xor_self, xor_xor_self]
  · rintro ⟨s, s', h⟩
    exact ⟨s 0, s' 0, h⟩
  · rintro ⟨s, s', h⟩
    exact ⟨fun _ => s, fun _ => s', h⟩

/-! ### The reduction to `goubinB2A` -/

/-- The wires of `goubinB2A` that give the same information as the inner wires `A` and the outer
wires `O`. The outer wire 0 with another outer wire gives the share `a`. The outer wire 1 with
another outer wire gives the share `b`. (The outer wires 0 and 1 give only the secret, but then
the set fails in each case.) -/
def core (A : Finset (Fin 10)) (O : Finset (Fin 3)) : Finset (Fin 10) :=
  A ∪ ((if 0 ∈ O ∧ (1 ∈ O ∨ 2 ∈ O) then {0} else ∅) ∪
    if 1 ∈ O ∧ (0 ∈ O ∨ 2 ∈ O) then {1} else ∅)

private theorem mem_core {A : Finset (Fin 10)} {O : Finset (Fin 3)} {i : Fin 10} :
    i ∈ core A O ↔ i ∈ A ∨ (0 ∈ O ∧ (1 ∈ O ∨ 2 ∈ O)) ∧ i = 0 ∨
      (1 ∈ O ∧ (0 ∈ O ∨ 2 ∈ O)) ∧ i = 1 := by
  unfold core
  rw [mem_union, mem_union]
  refine or_congr_right (or_congr ?_ ?_) <;> split <;> simp [*]

/-- The XOR with a constant is a bijection. -/
private def xorEquiv (c : BitVec k) : BitVec k ≃ BitVec k :=
  ⟨(· ^^^ c), (· ^^^ c), fun u => xor_xor_self u c, fun u => xor_xor_self u c⟩

private theorem mask_shift (a a' t : BitVec k) : a' ^^^ (t ^^^ (a ^^^ a')) = a ^^^ t := by
  rw [BitVec.xor_comm a', BitVec.xor_assoc, xor_xor_self, BitVec.xor_comm]

/-- **The reduction.** A set of wires of `goubinSNI` fails exactly if the related set of wires of
`goubinB2A` fails, for each word size. -/
theorem sniFails_iff (A : Finset (Fin 10)) (O : Finset (Fin 3)) :
    SniFails k (A.disjSum O) ↔ Fails k (core A O) := by
  have two₀ : ∀ O : Finset (Fin 3), 0 ∈ O → O ≠ {0} → 1 ∈ O ∨ 2 ∈ O := by decide
  have two₁ : ∀ O : Finset (Fin 3), 1 ∈ O → O ≠ {1} → 0 ∈ O ∨ 2 ∈ O := by decide
  constructor
  · -- A bijection for the core gives a bijection for the set: change the mask `t`.
    rintro ⟨s, s', h⟩
    refine ⟨s, s', fun hc => h ?_⟩
    obtain ⟨d, hd⟩ := hc.exists_equiv
    have hd' (q : BitVec k × BitVec k) (i : Fin 10) (hi : i ∈ core A O) :
        val (s' ^^^ (d q).1) (d q).1 (d q).2 i = val (s ^^^ q.1) q.1 q.2 i :=
      congrFun (hd q) ⟨i, hi⟩
    let g (q : BitVec k × BitVec k) : BitVec k :=
      if O = {0} then s ^^^ q.1 ^^^ (s' ^^^ (d q).1) else if O = {1} then q.1 ^^^ (d q).1 else 0
    refine sameDist_of_equiv (Equiv.prodShear d fun q => xorEquiv (g q)) ?_
    rintro ⟨q, t⟩
    funext ⟨i, hi⟩
    change sniVal (s' ^^^ (d q).1) (d q).1 (d q).2 (t ^^^ g q) i = sniVal (s ^^^ q.1) q.1 q.2 t i
    rcases i with i | j
    · exact hd' q i (mem_core.mpr (.inl (inl_mem_disjSum.mp hi)))
    · have hj : j ∈ O := inr_mem_disjSum.mp hi
      by_cases h₀ : O = {0}
      · have hg : g q = s ^^^ q.1 ^^^ (s' ^^^ (d q).1) := ite_eq_left h₀
        rw [h₀] at hj
        obtain rfl := mem_singleton.mp hj
        change s' ^^^ (d q).1 ^^^ (t ^^^ g q) = s ^^^ q.1 ^^^ t
        rw [hg, mask_shift]
      · by_cases h₁ : O = {1}
        · have hg : g q = q.1 ^^^ (d q).1 := (ite_eq_right h₀).trans (ite_eq_left h₁)
          rw [h₁] at hj
          obtain rfl := mem_singleton.mp hj
          change (d q).1 ^^^ (t ^^^ g q) = q.1 ^^^ t
          rw [hg, mask_shift]
        · have hg : t ^^^ g q = t := by
            rw [show g q = 0 from (ite_eq_right h₀).trans (ite_eq_right h₁)]
            simp
          rw [hg]
          match j with
          | 0 =>
            have e := hd' q 0 (mem_core.mpr (.inr (.inl ⟨⟨hj, two₀ O hj h₀⟩, rfl⟩)))
            exact congrArg (· ^^^ t) e
          | 1 =>
            have e := hd' q 1 (mem_core.mpr (.inr (.inr ⟨⟨hj, two₁ O hj h₁⟩, rfl⟩)))
            exact congrArg (· ^^^ t) e
          | 2 => rfl
  · -- A bijection for the set gives a bijection for the core: compute the shares.
    rintro ⟨s, s', h⟩
    refine ⟨s, s', fun hc => h ?_⟩
    obtain ⟨d, hd⟩ := hc.exists_equiv
    have hd' (q : (BitVec k × BitVec k) × BitVec k) (i : Fin 10 ⊕ Fin 3) (hi : i ∈ A.disjSum O) :
        sniVal (s' ^^^ (d q).1.1) (d q).1.1 (d q).1.2 (d q).2 i =
          sniVal (s ^^^ q.1.1) q.1.1 q.1.2 q.2 i := congrFun (hd q) ⟨i, hi⟩
    by_cases h₀₁ : 0 ∈ O ∧ 1 ∈ O
    · -- The two input shares give the secret.
      have e₀ : s' ^^^ (d 0).1.1 ^^^ (d 0).2 = s ^^^ 0 ^^^ 0 :=
        hd' 0 (.inr 0) (inr_mem_disjSum.mpr h₀₁.1)
      have e₁ : (d 0).1.1 ^^^ (d 0).2 = 0 ^^^ 0 := hd' 0 (.inr 1) (inr_mem_disjSum.mpr h₀₁.2)
      have e : s' = s := by
        rw [BitVec.xor_assoc, e₁] at e₀
        simpa using e₀
      rw [e]
    · have hs : SameDist (fun q : (BitVec k × BitVec k) × BitVec k => obs (core A O) s q.1)
          (fun q : (BitVec k × BitVec k) × BitVec k => obs (core A O) s' q.1) := by
        refine sameDist_of_equiv d fun q => funext fun ⟨i, hi⟩ => ?_
        change val (s' ^^^ (d q).1.1) (d q).1.1 (d q).1.2 i = val (s ^^^ q.1.1) q.1.1 q.1.2 i
        rcases mem_core.mp hi with hi | ⟨⟨h₀, h⟩, rfl⟩ | ⟨⟨h₁, h⟩, rfl⟩
        · exact hd' q (.inl i) (inl_mem_disjSum.mpr hi)
        · have h₂ := h.resolve_left fun h₁ => h₀₁ ⟨h₀, h₁⟩
          have e : s' ^^^ (d q).1.1 ^^^ (d q).2 = s ^^^ q.1.1 ^^^ q.2 :=
            hd' q (.inr 0) (inr_mem_disjSum.mpr h₀)
          have e₂ : (d q).2 = q.2 := hd' q (.inr 2) (inr_mem_disjSum.mpr h₂)
          rw [e₂] at e
          exact (BitVec.xor_left_inj q.2).mp e
        · have h₂ := h.resolve_left fun h₀ => h₀₁ ⟨h₀, h₁⟩
          have e : (d q).1.1 ^^^ (d q).2 = q.1.1 ^^^ q.2 :=
            hd' q (.inr 1) (inr_mem_disjSum.mpr h₁)
          have e₂ : (d q).2 = q.2 := hd' q (.inr 2) (inr_mem_disjSum.mpr h₂)
          rw [e₂] at e
          exact (BitVec.xor_left_inj q.2).mp e
      exact ((sameDist_fst (R' := BitVec k) (obs (core A O) s)).symm.trans hs).trans
        (sameDist_fst (obs (core A O) s'))

/-! ### The sum over the outer wires -/

private theorem powerset_outer : (univ : Finset (Fin 3)).powerset =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
  decide

private theorem core_empty (A : Finset (Fin 10)) : core A ∅ = A := by
  ext i; simp [mem_core]

private theorem core_zero (A : Finset (Fin 10)) : core A {0} = A := by
  ext i; simp [mem_core]

private theorem core_one (A : Finset (Fin 10)) : core A {1} = A := by
  ext i; simp [mem_core]

private theorem core_two (A : Finset (Fin 10)) : core A {2} = A := by
  ext i; simp [mem_core]

private theorem core_zero_two (A : Finset (Fin 10)) : core A {0, 2} = insert 0 A := by
  ext i; simp [mem_core, or_comm]

private theorem core_one_two (A : Finset (Fin 10)) : core A {1, 2} = insert 1 A := by
  ext i; simp [mem_core, or_comm]

/-- The two input shares of `goubinB2A` are a failure set, for each word size `k ≥ 1`. -/
theorem fails_of_shares (hk : 1 ≤ k) {P : Finset (Fin 10)} (h₀ : 0 ∈ P) (h₁ : 1 ∈ P) :
    Fails k P := by
  refine ⟨0, 1, fun h => ?_⟩
  obtain ⟨d, hd⟩ := h.exists_equiv
  have e₀ : (1 : BitVec k) ^^^ (d 0).1 = 0 ^^^ 0 := congrFun (hd 0) ⟨0, h₀⟩
  have e₁ : (d 0).1 = 0 := congrFun (hd 0) ⟨1, h₁⟩
  rw [e₁] at e₀
  have e := congrArg BitVec.toNat (show (1 : BitVec k) = 0 by simpa using e₀)
  simp [Nat.mod_eq_of_lt (show 1 < 2 ^ k from Nat.one_lt_two_pow (by omega))] at e

private theorem fails_core_shares (hk : 1 ≤ k) (A : Finset (Fin 10)) {O : Finset (Fin 3)}
    (h₀ : 0 ∈ O) (h₁ : 1 ∈ O) : Fails k (core A O) :=
  fails_of_shares hk (mem_core.mpr (.inr (.inl ⟨⟨h₀, .inl h₁⟩, rfl⟩)))
    (mem_core.mpr (.inr (.inr ⟨⟨h₁, .inl h₀⟩, rfl⟩)))

/-- The empty set of wires is not a failure set. -/
theorem not_fails_empty : ¬ Fails k ∅ := by
  rintro ⟨s, s', h⟩
  have e : obs ∅ s = obs ∅ s' := funext fun q => funext fun i => absurd i.2 (notMem_empty _)
  exact h (e ▸ SameDist.refl _)

section Function

variable {K : Type*}

private theorem failureFn_of_all [CommRing K] {F : Finset (Fin 10) → Prop} [DecidablePred F]
    {L : Finset (Fin 10)} (p : K) (h : ∀ P ⊆ L, F P) : failureFn F L p = 1 := by
  rw [failureFn_congr (F' := fun _ => True) p fun P hP => iff_true_intro (h P hP),
    failureFn_eq_sum]
  simp only [ite_true]
  exact sum_leakWeight L p

/-- The failure function of `goubinSNI` for the leaking inner wires `L` and all outer wires. -/
theorem failureFn_sniFails [CommRing K] (hk : 1 ≤ k) (L : Finset (Fin 10)) (p : K) :
    failureFn (SniFails k) (L.disjSum univ) p =
      (1 - p) ^ 2 * (1 + 2 * p) * failureFn (Fails k) L p +
        p ^ 2 * (1 - p) * (failureFn (fun A => Fails k (insert 0 A)) L p +
          failureFn (fun A => Fails k (insert 1 A)) L p) + p ^ 2 := by
  have e (O : Finset (Fin 3)) :
      (∑ A ∈ L.powerset, if SniFails k (A.disjSum O) then leakWeight L A p else 0) =
        failureFn (fun A => Fails k (core A O)) L p := by
    rw [← failureFn_eq_sum (fun A => SniFails k (A.disjSum O))]
    exact failureFn_congr p fun A _ => sniFails_iff A O
  have one {O : Finset (Fin 3)} (h₀ : 0 ∈ O) (h₁ : 1 ∈ O) :
      failureFn (fun A => Fails k (core A O)) L p = 1 :=
    failureFn_of_all p fun A _ => fails_core_shares hk A h₀ h₁
  have w (O : Finset (Fin 3)) :
      leakWeight univ O p = p ^ O.card * (1 - p) ^ (3 - O.card) := rfl
  rw [failureFn_disjSum]
  simp only [e, w]
  rw [powerset_outer, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, one (O := {0, 1}) (by decide) (by decide),
    one (O := {0, 1, 2}) (by decide) (by decide)]
  simp only [core_empty, core_zero, core_one, core_two, core_zero_two, core_one_two]
  rw [show (∅ : Finset (Fin 3)).card = 0 from rfl, show ({0} : Finset (Fin 3)).card = 1 from rfl,
    show ({1} : Finset (Fin 3)).card = 1 from rfl, show ({2} : Finset (Fin 3)).card = 1 from rfl,
    show ({0, 1} : Finset (Fin 3)).card = 2 from rfl,
    show ({0, 2} : Finset (Fin 3)).card = 2 from rfl,
    show ({1, 2} : Finset (Fin 3)).card = 2 from rfl,
    show ({0, 1, 2} : Finset (Fin 3)).card = 3 from rfl]
  ring

/-- The difference of the two failure functions. For `0 ≤ p ≤ 1` the two terms are not
negative. -/
private theorem failureFn_sub [CommRing K] (hk : 1 ≤ k) (L : Finset (Fin 10)) (p : K) :
    failureFn (SniFails k) (L.disjSum univ) p - failureFn (Fails k) L p =
      p ^ 2 * (1 - failureFn (Fails k) L p) +
        p ^ 2 * (1 - p) * ((failureFn (fun A => Fails k (insert 0 A)) L p -
          failureFn (Fails k) L p) + (failureFn (fun A => Fails k (insert 1 A)) L p -
          failureFn (Fails k) L p)) := by
  rw [failureFn_sniFails hk]
  ring

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

private theorem insert_term_nonneg (L : Finset (Fin 10)) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    0 ≤ p ^ 2 * (1 - p) * ((failureFn (fun A => Fails k (insert 0 A)) L p -
          failureFn (Fails k) L p) + (failureFn (fun A => Fails k (insert 1 A)) L p -
          failureFn (Fails k) L p)) := by
  have h (i : Fin 10) :
      0 ≤ failureFn (fun A => Fails k (insert i A)) L p - failureFn (Fails k) L p :=
    sub_nonneg.mpr (failureFn_mono h₀ h₁ fun A _ hA => hA.mono (subset_insert i A))
  exact mul_nonneg (mul_nonneg (pow_nonneg h₀ 2) (sub_nonneg.mpr h₁)) (add_nonneg (h 0) (h 1))

private theorem failureFn_le_sni (hk : 1 ≤ k) (L : Finset (Fin 10)) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    failureFn (Fails k) L p ≤ failureFn (SniFails k) (L.disjSum univ) p := by
  rw [← sub_nonneg, failureFn_sub hk]
  exact add_nonneg (mul_nonneg (pow_nonneg h₀ 2) (sub_nonneg.mpr (failureFn_le_one h₀ h₁)))
    (insert_term_nonneg L h₀ h₁)

private theorem failureFn_lt_sni (hk : 1 ≤ k) (L : Finset (Fin 10)) (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (Fails k) L p < failureFn (SniFails k) (L.disjSum univ) p := by
  rw [← sub_pos, failureFn_sub hk]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos h₀ 2) (sub_pos.mpr (failureFn_lt_one h₀.le h₁ not_fails_empty)))
    (insert_term_nonneg L h₀.le h₁.le)

end Function

/-! ### The failure coefficients -/

/-- The failure coefficients of `goubinB2A` for `k ≥ 3`, when the wires `core ∅ O` also leak. -/
def coreCoeffs (O : Finset (Fin 3)) : List ℕ :=
  if 0 ∈ O ∧ 1 ∈ O then [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
  else if O = {0, 2} then [0, 2, 29, 106, 204, 251, 210, 120, 45, 10, 1]
  else if O = {1, 2} then [0, 5, 39, 118, 210, 252, 210, 120, 45, 10, 1]
  else [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1]

/-- The complements that do not contain the wire `j`. -/
private def cofacesWithout (j : Fin 10) : List (List (Fin 10)) :=
  cofaces.filter fun l => decide (j ∉ l)

private theorem coeffs_insert_zero : ∀ i ∈ range 11,
    failureCoeff (fun P : Finset (Fin 10) => ∀ l ∈ cofacesWithout 0, ∃ i ∈ l, i ∈ P)
      univ i = [0, 2, 29, 106, 204, 251, 210, 120, 45, 10, 1].getD i 0 := by
  decide +kernel

private theorem coeffs_insert_one : ∀ i ∈ range 11,
    failureCoeff (fun P : Finset (Fin 10) => ∀ l ∈ cofacesWithout 1, ∃ i ∈ l, i ∈ P)
      univ i = [0, 5, 39, 118, 210, 252, 210, 120, 45, 10, 1].getD i 0 := by
  decide +kernel

/-- With the wire `j`, only the complements without `j` are a condition. -/
private theorem fails_insert_iff (hk : 3 ≤ k) (j : Fin 10) (P : Finset (Fin 10)) :
    Fails k (insert j P) ↔ ∀ l ∈ cofacesWithout j, ∃ i ∈ l, i ∈ P := by
  rw [fails_iff_cofaces hk]
  constructor
  · intro h l hl
    obtain ⟨hl, hj⟩ := List.mem_filter.mp hl
    have hj : j ∉ l := of_decide_eq_true hj
    obtain ⟨i, hi, hP⟩ := h l hl
    exact ⟨i, hi, (mem_insert.mp hP).resolve_left fun e => hj (e ▸ hi)⟩
  · intro h l hl
    by_cases hj : j ∈ l
    · exact ⟨j, hj, mem_insert_self j P⟩
    · obtain ⟨i, hi, hP⟩ := h l (List.mem_filter.mpr ⟨hl, decide_eq_true hj⟩)
      exact ⟨i, hi, mem_insert_of_mem hP⟩

private theorem failureCoeff_core (hk : 3 ≤ k) (O : Finset (Fin 3)) {i : ℕ} (hi : i < 11) :
    failureCoeff (fun A => SniFails k (A.disjSum O)) univ i = (coreCoeffs O).getD i 0 := by
  have hO : O ∈ (univ : Finset (Fin 3)).powerset := mem_powerset.mpr (subset_univ O)
  have base : failureCoeff (Fails k) univ i =
      [0, 0, 15, 104, 204, 251, 210, 120, 45, 10, 1].getD i 0 := by
    rw [← goubinB2A_failureCoeff hk, ← map_wire, failureCoeff_map]
    exact failureCoeff_congr (fun P _ => (isFailureSet_map P).symm) i
  have full (h₀ : 0 ∈ O) (h₁ : 1 ∈ O) : failureCoeff (fun A => Fails k (core A O)) univ i =
      [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1].getD i 0 := by
    have h : ∀ i < 11, Nat.choose 10 i =
        [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1].getD i 0 := by decide
    rw [← h i hi]
    unfold failureCoeff
    rw [filter_true_of_mem fun A _ => fails_core_shares (by omega) A h₀ h₁, card_powersetCard]
    rfl
  rw [failureCoeff_congr fun A _ => sniFails_iff A O]
  rw [powerset_outer] at hO
  simp only [mem_insert, mem_singleton] at hO
  rcases hO with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [core_empty]
    exact base
  · simp only [core_zero]
    exact base
  · simp only [core_one]
    exact base
  · simp only [core_two]
    exact base
  · exact full (by decide) (by decide)
  · simp only [core_zero_two]
    exact (failureCoeff_congr (fun P _ => fails_insert_iff hk 0 P) i).trans
      (coeffs_insert_zero i (mem_range.mpr hi))
  · simp only [core_one_two]
    exact (failureCoeff_congr (fun P _ => fails_insert_iff hk 1 P) i).trans
      (coeffs_insert_one i (mem_range.mpr hi))
  · exact full (by decide) (by decide)

private theorem sum_coreCoeffs : ∀ i ∈ range 14,
    (∑ O ∈ (univ : Finset (Fin 3)).powerset,
      if O.card ≤ i then (coreCoeffs O).getD (i - O.card) 0 else 0) =
      [0, 0, 16, 167, 639, 1252, 1707, 1715, 1287, 715, 286, 78, 13, 1].getD i 0 := by
  decide +kernel

private theorem failureCoeff_sniFails (hk : 3 ≤ k) (i : ℕ) :
    failureCoeff (SniFails k) (univ.disjSum univ) i =
      [0, 0, 16, 167, 639, 1252, 1707, 1715, 1287, 715, 286, 78, 13, 1].getD i 0 := by
  by_cases hi : i < 14
  · rw [← sum_coreCoeffs i (mem_range.mpr hi), failureCoeff_disjSum]
    refine sum_congr rfl fun O _ => ?_
    split
    · by_cases hi' : i - O.card < 11
      · exact failureCoeff_core hk O hi'
      · rw [failureCoeff_eq_zero_of_card_lt _ _ (by simp; omega)]
        have h : (coreCoeffs O).length = 11 := by
          unfold coreCoeffs
          split
          · rfl
          · split
            · rfl
            · split <;> rfl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    · rfl
  · rw [failureCoeff_eq_zero_of_card_lt _ _ (by simp; omega)]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    rfl

/-! ### The wires of the output shares -/

/-- The output shares of `goubinB2A` are the wires 9 and 1. -/
theorem goubinB2A_out (k : ℕ) (j : Fin 2) :
    ((goubinB2A k).toGadget (wordInterp k)).out 0 j = wire k (![9, 1] j) := by
  match j with
  | 0 => rfl
  | 1 => rfl

/-- The output shares of `goubinSNI` are the inner wires 9 and 1. -/
theorem goubinSNI_out (k : ℕ) (j : Fin 2) :
    ((goubinSNI k).toGadget (wordInterp k)).out 0 j = sniWire k (.inl (![9, 1] j)) := by
  match j with
  | 0 => rfl
  | 1 => rfl

end GoubinExact

open GoubinExact

/-! ### The circuits -/

section Circuit

variable {K : Type*}

/-- **The failure function of `goubinSNI`**, for each word size `k ≥ 1`. The leaking wires are the
three outer wires and the inner wires with a number in `L`. The failure function is a function of
three failure functions of `goubinB2A` for the leaking wires with a number in `L`: the wires `L`
alone, with the input share 0, and with the input share 1. -/
theorem goubinSNI_failureFn_eq [CommRing K] (hk : 1 ≤ k) (L : Finset (Fin 10)) (p : K) :
    failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((L.disjSum univ).map (sniWire k)) p =
      (1 - p) ^ 2 * (1 + 2 * p) *
          failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
            (L.map (wire k)) p +
        p ^ 2 * (1 - p) *
          (failureFn (fun P => IsFailureSet ((goubinB2A k).toGadget (wordInterp k))
              (xorEncoding 2 k) (insert (wire k 0) P)) (L.map (wire k)) p +
            failureFn (fun P => IsFailureSet ((goubinB2A k).toGadget (wordInterp k))
              (xorEncoding 2 k) (insert (wire k 1) P)) (L.map (wire k)) p) + p ^ 2 := by
  have h (i : Fin 10) : failureFn (fun P => IsFailureSet ((goubinB2A k).toGadget (wordInterp k))
      (xorEncoding 2 k) (insert (wire k i) P)) (L.map (wire k)) p =
      failureFn (fun A => Fails k (insert i A)) L p := by
    rw [failureFn_map]
    refine failureFn_congr p fun A _ => ?_
    rw [← map_insert]
    exact isFailureSet_map _
  rw [h, h, failureFn_map, failureFn_map, failureFn_congr p fun P _ => isFailureSet_map_sniWire P,
    failureFn_congr p fun P _ => isFailureSet_map P]
  exact failureFn_sniFails hk L p

private theorem failureFn_b2a [CommRing K] (L : Finset (Fin 10)) (p : K) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (L.map (wire k)) p = failureFn (Fails k) L p := by
  rw [failureFn_map]
  exact failureFn_congr p fun P _ => isFailureSet_map P

private theorem failureFn_sni [CommRing K] (L : Finset (Fin 10)) (p : K) :
    failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
      ((L.disjSum univ).map (sniWire k)) p = failureFn (SniFails k) (L.disjSum univ) p := by
  rw [failureFn_map]
  exact failureFn_congr p fun P _ => isFailureSet_map_sniWire P

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

/-- **The comparison for each selection of inner wires.** The failure function of `goubinB2A` for
the leaking wires `L` is at most the failure function of `goubinSNI` for the inner wires with the
same numbers and the three outer wires. -/
theorem goubinB2A_failureFn_le_goubinSNI_of_inner (hk : 1 ≤ k) (L : Finset (Fin 10))
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (L.map (wire k)) p ≤
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((L.disjSum univ).map (sniWire k)) p := by
  rw [failureFn_b2a, failureFn_sni]
  exact failureFn_le_sni hk L h₀ h₁

/-- The comparison for each selection of inner wires is strict for `0 < p < 1`. -/
theorem goubinB2A_failureFn_lt_goubinSNI_of_inner (hk : 1 ≤ k) (L : Finset (Fin 10))
    (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (L.map (wire k)) p <
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((L.disjSum univ).map (sniWire k)) p := by
  rw [failureFn_b2a, failureFn_sni]
  exact failureFn_lt_sni hk L h₀ h₁

/-- **The comparison when all wires leak.** For each word size `k ≥ 1`, the failure function of
`goubinB2A k` is at most the failure function of `goubinSNI k`. -/
theorem goubinB2A_failureFn_le_goubinSNI (hk : 1 ≤ k) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinB2A k).wires p ≤
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinSNI k).wires p := by
  rw [← map_wire, ← map_sniWire]
  exact goubinB2A_failureFn_le_goubinSNI_of_inner hk univ h₀ h₁

/-- The comparison when all wires leak is strict for `0 < p < 1`. -/
theorem goubinB2A_failureFn_lt_goubinSNI (hk : 1 ≤ k) (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinB2A k).wires p <
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        (goubinSNI k).wires p := by
  rw [← map_wire, ← map_sniWire]
  exact goubinB2A_failureFn_lt_goubinSNI_of_inner hk univ h₀ h₁

private theorem outWires_b2a (k : ℕ) :
    ((goubinB2A k).toGadget (wordInterp k)).outWires univ = ({9, 1} : Finset (Fin 10)).map (wire k) := by
  ext w
  simp only [Gadget.outWires, mem_image, mem_univ, true_and, Prod.exists, mem_map, mem_insert,
    mem_singleton, exists_eq_or_imp, exists_eq_left, Fin.exists_fin_one, Fin.exists_fin_two]
  exact or_congr (by rw [goubinB2A_out]; rfl) (by rw [goubinB2A_out]; rfl)

private theorem outWires_sni (k : ℕ) :
    ((goubinSNI k).toGadget (wordInterp k)).outWires univ =
      ({.inl 9, .inl 1} : Finset (Fin 10 ⊕ Fin 3)).map (sniWire k) := by
  ext w
  simp only [Gadget.outWires, mem_image, mem_univ, true_and, Prod.exists, mem_map, mem_insert,
    mem_singleton, exists_eq_or_imp, exists_eq_left, Fin.exists_fin_one, Fin.exists_fin_two]
  exact or_congr (by rw [goubinSNI_out]; rfl) (by rw [goubinSNI_out]; rfl)

/-- **The comparison when the output wires do not leak**, for `0 < p < 1`. In `goubinB2A` the input
share 1 is also an output share. Thus this wire does not leak in this convention. -/
theorem goubinB2A_failureFn_lt_goubinSNI_of_not_out (hk : 1 ≤ k) (h₀ : 0 < p) (h₁ : p < 1) :
    failureFn (IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((goubinB2A k).wires \ ((goubinB2A k).toGadget (wordInterp k)).outWires univ) p <
      failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
        ((goubinSNI k).wires \ ((goubinSNI k).toGadget (wordInterp k)).outWires univ) p := by
  have e : (univ : Finset (Fin 10)).disjSum (univ : Finset (Fin 3)) \ {.inl 9, .inl 1} =
      ((univ : Finset (Fin 10)) \ {9, 1}).disjSum univ := by decide
  rw [← map_wire, ← map_sniWire, outWires_b2a, outWires_sni, ← map_sdiff, ← map_sdiff, e]
  exact goubinB2A_failureFn_lt_goubinSNI_of_inner hk _ h₀ h₁

end Order

/-- **The failure coefficients of `goubinSNI`** are the same for each word size `k ≥ 3`. -/
theorem goubinSNI_failureCoeff (hk : 3 ≤ k) (i : ℕ) :
    failureCoeff (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinSNI k).wires i =
        [0, 0, 16, 167, 639, 1252, 1707, 1715, 1287, 715, 286, 78, 13, 1].getD i 0 := by
  rw [← map_sniWire, failureCoeff_map, failureCoeff_congr fun P _ => isFailureSet_map_sniWire P]
  exact failureCoeff_sniFails hk i

/-- **The failure function of `goubinSNI` as a polynomial**, for each word size `k ≥ 3` and for the
13 wires of the circuit. -/
theorem goubinSNI_failureFn [CommRing K] (hk : 3 ≤ k) (p : K) :
    failureFn (IsFailureSet ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k))
      (goubinSNI k).wires p =
      16 * p ^ 2 * (1 - p) ^ 11 + 167 * p ^ 3 * (1 - p) ^ 10 + 639 * p ^ 4 * (1 - p) ^ 9 +
        1252 * p ^ 5 * (1 - p) ^ 8 + 1707 * p ^ 6 * (1 - p) ^ 7 + 1715 * p ^ 7 * (1 - p) ^ 6 +
        1287 * p ^ 8 * (1 - p) ^ 5 + 715 * p ^ 9 * (1 - p) ^ 4 + 286 * p ^ 10 * (1 - p) ^ 3 +
        78 * p ^ 11 * (1 - p) ^ 2 + 13 * p ^ 12 * (1 - p) + p ^ 13 := by
  unfold failureFn
  rw [goubinSNI_card_wires]
  simp only [goubinSNI_failureCoeff hk, sum_range_succ, range_zero, sum_empty]
  simp

/-- For one output, `goubinSNI` is `(1, p, ε)`-RPC, where `ε` is the probability that one or more
wires leak. The value `ε` is smaller than one for `p < 1`. The conversion `goubinB2A` has no such
bound for `k ≥ 2` (`Masking.goubinB2A_isRPC_one_le`). -/
theorem goubinSNI_isRPC [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K} (k : ℕ)
    (L : Finset (Option (Wire (goubinSNI k).inputCount (goubinSNI k).size))) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) :
    IsRPC ((goubinSNI k).toGadget (wordInterp k)) L 1 p (1 - (1 - p) ^ L.card) := by
  have h := (goubinSNI_isSNI k).isRPC_of_le (m := 0) (t := 1) (Nat.zero_le 1) (by simp) L h₀ h₁
  refine h.mono (le_of_eq ?_)
  have hs := add_pow p (1 - p) L.card
  have he : range (L.card + 1) = insert 0 (Ioc 0 L.card) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [he, sum_insert (by simp), add_sub_cancel, one_pow, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one] at hs
  rw [sum_congr rfl fun i _ => show (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i) =
    p ^ i * (1 - p) ^ (L.card - i) * (L.card.choose i : K) by ring]
  exact eq_sub_of_add_eq' hs.symm

end Circuit

end Masking
