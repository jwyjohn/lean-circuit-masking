/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Borrow
public import Masking.Complexity.Measures
public import Masking.Security.Relations
import Masking.Circuit.Execution
import Mathlib.Tactic.FinCases

/-!
# Goubin's first-order conversions

Goubin (CHES 2001) gave conversions between Boolean and arithmetic masking with two shares.
Both circuits preserve the secret at every width. For a uniform input sharing and an
independent uniform word, each individual wire has a secret-independent distribution.

## Boolean to arithmetic

The secret is `x = x' ⊕ r`. The result is `A` with `x = A + r`, thus `A = (x' ⊕ r) - r`.
The function `Φ x' r = (x' ⊕ r) - r` is XOR-affine in `r` (`Masking.goubinPhi_isXorAffine`).
Thus `Φ x' r = Φ x' γ ⊕ Φ x' (γ ⊕ r) ⊕ x'` for each `γ`.
The circuit uses five XOR gates, two subtraction gates and one fresh word at every width.

## Arithmetic to Boolean

The secret is `x = A + r`. The result is `x'` with `x = x' ⊕ r`.
The circuit computes the carries of the addition. It uses one fresh word and
`10 + 5 * (k - 1)` gates with natural subtraction. This is `5 * k + 5` for positive
widths. At widths zero and one the loop has no iterations.

## Main definitions

* `Masking.goubinPhi`: the function `Φ`. Coron names it `Ψ`.
* `Masking.goubinB2A k`: the circuit of the Boolean to arithmetic conversion.
* `Masking.goubinA2B k`: the circuit of the arithmetic to Boolean conversion.
* `Masking.goubinSNI k`: Coron's variant (CHES 2017) has order-one SNI at every width.
  It uses nine gates and two fresh words.

## References

* L. Goubin, *A Sound Method for Switching between Boolean and Arithmetic Masking*, CHES 2001.
* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-! ### The function `Φ` -/

/-- Goubin's function `Φ x r = (x ⊕ r) - r`. -/
def goubinPhi (x r : BitVec k) : BitVec k := (x ^^^ r) - r

theorem goubinPhi_add (x r : BitVec k) : goubinPhi x r + r = x ^^^ r := by
  exact BitVec.sub_add_cancel _ _

@[simp]
theorem goubinPhi_zero_right (x : BitVec k) : goubinPhi x 0 = x := by
  simp [goubinPhi]

@[simp]
theorem goubinPhi_zero_left (r : BitVec k) : goubinPhi 0 r = 0 := by
  simp [goubinPhi]

/-- Bit `i` of `Φ x r`: the bit `x_i` and the borrow. -/
theorem getLsbD_goubinPhi (x r : BitVec k) (i : ℕ) (hi : i < k) :
    (goubinPhi x r).getLsbD i = (x.getLsbD i ^^ borrow (x ^^^ r) r i) := by
  simp [goubinPhi, getLsbD_sub_eq_borrow _ _ i hi]

/-- Goubin's theorem: for each `x`, the function `r ↦ (x ⊕ r) - r` is XOR-affine.
The statement holds for each word size. -/
theorem goubinPhi_isXorAffine (x : BitVec k) : IsXorAffine (goubinPhi x) := by
  rw [isXorAffine_iff_bits]
  intro i hi a b
  simp only [getLsbD_goubinPhi _ _ i hi, borrow_xor_self_affine]
  simp [Bool.xor_left_comm]

/-- The identity that the conversion algorithms use. -/
theorem goubinPhi_xor (x r s : BitVec k) :
    goubinPhi x (r ^^^ s) = x ^^^ goubinPhi x r ^^^ goubinPhi x s := by
  rw [goubinPhi_isXorAffine x r s, goubinPhi_zero_right]
  ac_rfl

/-- The identity for a XOR of the elements of a list.
The term `x` occurs when the length of the list is even. -/
theorem goubinPhi_foldr_xor (x : BitVec k) (rs : List (BitVec k)) :
    goubinPhi x (rs.foldr (· ^^^ ·) 0) =
      (rs.map (goubinPhi x)).foldr (· ^^^ ·) (if rs.length % 2 = 0 then x else 0) := by
  have shift (xs : List (BitVec k)) (z : BitVec k) :
      x ^^^ xs.foldr (· ^^^ ·) z = xs.foldr (· ^^^ ·) (x ^^^ z) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons, ← ih]
      ac_rfl
  induction rs with
  | nil => exact goubinPhi_zero_right _
  | cons r rs ih =>
    simp only [List.foldr_cons, List.map_cons, goubinPhi_xor, ih, List.length_cons]
    rw [BitVec.xor_comm x (goubinPhi x r), BitVec.xor_assoc, shift]
    by_cases h : rs.length % 2 = 0
    · simp [h, show (rs.length + 1) % 2 ≠ 0 by omega]
    · simp [h, show (rs.length + 1) % 2 = 0 by omega]

/-- The variant with an addition is XOR-affine also. -/
theorem isXorAffine_xor_add (x : BitVec k) : IsXorAffine (fun r : BitVec k => (x ^^^ r) + r) := by
  have carry (a b : BitVec k) (i : ℕ) :
      BitVec.carry i (x ^^^ (a ^^^ b)) (a ^^^ b) false =
        (BitVec.carry i (x ^^^ a) a false ^^ BitVec.carry i (x ^^^ b) b false) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [carry_xor_self_succ, carry_xor_self_succ, carry_xor_self_succ, ih]
      cases x.getLsbD i <;> simp
  rw [isXorAffine_iff_bits]
  intro i hi a b
  simp
  simp only [getLsbD_add_eq_carry _ _ i hi, BitVec.getLsbD_xor, carry]
  simp [Bool.xor_left_comm]
  cases x.getLsbD i <;> cases BitVec.carry i (x ^^^ a) a false <;>
    cases BitVec.carry i (x ^^^ b) b false <;> rfl

/-- At widths of at least three bits, some `r` makes `x ↦ Φ x r` fail XOR affinity.
At `r = 0` this map is the identity. -/
theorem not_isXorAffine_goubinPhi_left (hk : 3 ≤ k) :
    ¬ ∀ r : BitVec k, IsXorAffine (fun x => goubinPhi x r) := by
  intro h
  apply not_isXorAffine_add_one hk
  have he := (h (-1)).comp (isXorAffine_xor_const (-1))
  simpa [Function.comp_def, goubinPhi, BitVec.xor_assoc] using he

/-! ### Boolean to arithmetic -/

/-- The result of Goubin's Boolean to arithmetic conversion as a function. -/
def goubinB2AFn (x' r γ : BitVec k) : BitVec k :=
  goubinPhi x' (γ ^^^ r) ^^^ (goubinPhi x' γ ^^^ x')

/-- The result does not depend on the random value `γ`. -/
theorem goubinB2AFn_eq (x' r γ : BitVec k) : goubinB2AFn x' r γ = (x' ^^^ r) - r := by
  rw [goubinB2AFn, goubinPhi_xor, BitVec.xor_comm (goubinPhi x' γ)]
  rw [BitVec.xor_comm (x' ^^^ goubinPhi x' γ) (goubinPhi x' r), BitVec.xor_assoc]
  simp [goubinPhi]

/-- The program of Goubin's Boolean to arithmetic conversion.
The inputs are the Boolean shares `x'` and `r`. The outputs are the arithmetic shares `A`
and `r`. -/
def goubinB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x' := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.xor x' γ
  let t ← Word.sub t γ
  let t ← Word.xor t x'
  let g ← Word.xor γ r
  let a ← Word.xor x' g
  let a ← Word.sub a g
  let a ← Word.xor a t
  pure [[a, r]]

/-- The circuit of Goubin's Boolean to arithmetic conversion. -/
def goubinB2A (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinB2ABody k)

theorem goubinB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2ABody k) = true := by
  rfl

/-- The cost is 7 gates for each word size. -/
theorem goubinB2A_size (k : ℕ) : (goubinB2A k).size = 7 := by
  rfl

/-- The Boolean masking count charges the two subtraction symbols at every width. -/
theorem goubinB2A_xorNonlinearCount (k : ℕ) : (goubinB2A k).xorNonlinearCount = 2 := by
  rfl

open Word (valAt inputs)

private structure Values {n : ℕ} (s : Word.State k n) (x : Fin n → BitVec k)
    (vs : List (BitVec k)) : Prop where
  len : vs.length = n + s.size
  get : ∀ i (hi : i < vs.length), valAt s x i = vs[i]

private theorem Values.gate {n : ℕ} {s : Word.State k n} {x : Fin n → BitVec k}
    {vs : List (BitVec k)} (h : Values s x vs) (o : WordOp k) (args : List WireId)
    (ha : args.length = (wordSignature k).Arity o)
    (hb : ∀ i ∈ args, i < vs.length) :
    Values (emitL o args s).2 x
      (vs ++ [wordInterp k o (fun i => vs[args.getD i.val 0]?.getD 0)]) := by
  obtain ⟨t, et, ht, vt⟩ := Word.run_emitL s o args ha
    (fun i hi => h.len ▸ hb i hi)
  rw [et]
  refine ⟨by simp [h.len, ht.size, Nat.add_assoc], ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases he : i < vs.length
  · rw [List.getElem_append_left he, ht.old x i (h.len ▸ he), h.get i he]
  · have hi' : i = vs.length := by omega
    subst i
    simp only [List.getElem_append_right (Nat.le_refl vs.length), Nat.sub_self,
      List.getElem_cons_zero]
    rw [← h.len] at vt
    rw [vt]
    congr 1
    funext j
    have hj : j.val < args.length := ha.symm ▸ j.isLt
    have hj' := hb args[j.val] (List.getElem_mem hj)
    rw [← List.getElem_eq_getD (h := hj), h.get _ hj', List.getElem?_eq_getElem hj']
    rfl

private theorem Values.output {r : ℕ} (body : BuildM (wordSignature k) (1 * 2 + r)
    (List (List WireId))) {x : Fin 1 → Fin 2 → BitVec k} {ρ : Fin r → BitVec k}
    {vs : List (BitVec k)} (h : Values body.run'.2 (inputs x ρ) vs)
    (i j : ℕ) (e : body.run'.1 = [[i, j]]) (hi : i < vs.length) (hj : j < vs.length) :
    ((MaskedCircuit.build 1 2 2 1 r body).toGadget (wordInterp k)).output x ρ 0 =
      ![vs[i], vs[j]] := by
  have eq : body.run' = ([[i, j]], body.run'.2) := Prod.ext e rfl
  apply List.ofFn_injective
  rw [Word.output_list (o := 2) eq rfl x ρ 0, List.map_cons, List.map_cons, List.map_nil,
    h.get i hi, h.get j hj]
  rfl

private theorem goubin_inputs (s : Word.State k 3) (hs : s.size = 0)
    (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    Values s (inputs x ρ) [x 0 0, x 0 1, ρ 0] := by
  refine ⟨by simp [hs], fun i hi => ?_⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl | rfl
  · exact Word.valAt_share s x ρ 0 0
  · exact Word.valAt_share s x ρ 0 1
  · exact Word.valAt_rand s x ρ 0

private theorem goubinB2A_values (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    let a := x 0 0
    let b := x 0 1
    let γ := ρ 0
    let g := γ ^^^ b
    Values (goubinB2ABody k).run'.2 (inputs x ρ)
      [a, b, γ, a ^^^ γ, goubinPhi a γ, goubinPhi a γ ^^^ a,
       g, a ^^^ g, goubinPhi a g, goubinB2AFn a b γ] := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := goubin_inputs s rfl x ρ
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .sub [3, 2] rfl (by simp)
  have h := h.gate .xor [4, 0] rfl (by simp)
  have h := h.gate .xor [2, 1] rfl (by simp)
  have h := h.gate .xor [0, 6] rfl (by simp)
  have h := h.gate .sub [7, 6] rfl (by simp)
  exact h.gate .xor [8, 5] rfl (by simp)

/-- The output tuple consists of the converted share and the original second share. -/
theorem goubinB2A_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinB2A k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1] := by
  have h := Values.output (goubinB2ABody k) (goubinB2A_values x γ) 9 1 rfl
    (by simp) (by simp)
  simpa [goubinB2A, goubinB2AFn_eq] using h

/-- Correctness: the conversion keeps the secret. -/
theorem goubinB2A_implements (k : ℕ) :
    Implements ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x γ i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [goubinB2A_output k x γ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two]

private abbrev Binary (k : ℕ) := BitVec k → BitVec k → BitVec k
private abbrev Ternary (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k

/-- Compare the law of one wire across secrets. The second share and the fresh word
are independent uniform words. The function `first` recovers the first share. -/
private def Safe (first : Binary k) (f : Ternary k) : Prop :=
  ∀ s s' : BitVec k,
    SameDist (fun p : BitVec k × BitVec k => f (first s p.1) p.1 p.2)
      (fun p : BitVec k × BitVec k => f (first s' p.1) p.1 p.2)

private theorem xor_bij (a : BitVec k) : Function.Bijective (a ^^^ ·) :=
  Function.Involutive.bijective (by intro b; simp [← BitVec.xor_assoc])

private theorem sub_bij (a : BitVec k) : Function.Bijective (a - ·) :=
  Function.Involutive.bijective (by intro b; simp)

private theorem safe_of_pair {first : Binary k} (u : Binary k) (v : Ternary k)
    (hu : ∀ s, Function.Bijective (fun b => u (first s b) b))
    (hv : ∀ a b, Function.Bijective (v a b)) (g : Binary k) :
    Safe first (fun a b γ => g (u a b) (v a b γ)) := by
  let e (s : BitVec k) := (Equiv.ofBijective _ (hu s)).prodShear
    (fun b => Equiv.ofBijective _ (hv (first s b) b))
  intro s s'
  exact (sameDist_comp_equiv (e s) (Function.uncurry g)).trans
    (sameDist_comp_equiv (e s') (Function.uncurry g)).symm

private theorem safe_second {first : Binary k} (g : Binary k) :
    Safe first (fun _ b γ => g b γ) :=
  safe_of_pair (fun _ b => b) (fun _ _ γ => γ) (fun _ => Function.bijective_id)
    (fun _ _ => Function.bijective_id) g

private theorem safe_first {first : Binary k} (hf : ∀ s, Function.Bijective (first s))
    (g : Binary k) : Safe first (fun a _ γ => g a γ) :=
  safe_of_pair (fun a _ => a) (fun _ _ γ => γ) hf (fun _ _ => Function.bijective_id) g

private theorem safe_output {first : Binary k} (f : Ternary k) (out : Binary k)
    (ho : ∀ s, Function.Bijective (out s))
    (he : ∀ s b γ, f (first s b) b γ = out s b) : Safe first f := by
  intro s s'
  simp only [he]
  exact (isUniform_of_bijective (ho s)).fst.sameDist (isUniform_of_bijective (ho s')).fst

private theorem safe_mixed (g : Binary k) :
    Safe (k := k) (· ^^^ ·) (fun a b γ => g a (γ ^^^ b)) := by
  apply safe_of_pair (fun a _ => a) (fun _ b γ => γ ^^^ b) xor_bij _ g
  exact fun _ b => Function.Involutive.bijective (by intro γ; simp [BitVec.xor_assoc])

private theorem safe_b2a (f : Ternary k) (he : ∀ a b γ, f a b γ = (a ^^^ b) - b) :
    Safe (· ^^^ ·) f :=
  safe_output f (· - ·) sub_bij (by intro s b γ; rw [he]; simp [BitVec.xor_assoc])

private abbrev triple (a b γ : BitVec k) : Fin 3 → BitVec k :=
  inputs (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ)

private def SafeState (first : Binary k) (s : Word.State k 3) : Prop :=
  ∀ i, i < 3 + s.size → Safe first (fun a b γ => valAt s (triple a b γ) i)

private theorem safe_list {s : Word.State k 3} {first : Binary k}
    (fs : List (Ternary k)) (h : ∀ a b γ, Values s (triple a b γ)
      (fs.map (fun f => f a b γ))) (hs : ∀ f ∈ fs, Safe first f) :
    SafeState first s := by
  intro i hi
  have hil : i < fs.length := by
    simpa only [List.length_map] using (show i < (fs.map (fun f => f 0 0 0)).length by
      rw [(h 0 0 0).len]
      exact hi)
  have he : (fun a b γ => valAt s (triple a b γ) i) = fs[i] := by
    funext a b γ
    rw [(h a b γ).get i (by simpa using hil), List.getElem_map]
  rw [he]
  exact hs _ (List.getElem_mem hil)

private theorem goubinB2A_safe (k : ℕ) :
    SafeState (· ^^^ ·) (goubinB2ABody k).run'.2 := by
  refine safe_list [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ,
    fun a _ γ => a ^^^ γ, fun a _ γ => goubinPhi a γ, fun a _ γ => goubinPhi a γ ^^^ a,
    fun _ b γ => γ ^^^ b, fun a b γ => a ^^^ (γ ^^^ b),
    fun a b γ => goubinPhi a (γ ^^^ b), goubinB2AFn]
    (fun a b γ => goubinB2A_values (fun _ => ![a,b]) (fun _ => γ)) ?_
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_first xor_bij (fun a _ => a)
  · exact safe_second (fun b _ => b)
  · exact safe_second (fun _ γ => γ)
  · exact safe_first xor_bij (· ^^^ ·)
  · exact safe_first xor_bij goubinPhi
  · exact safe_first xor_bij (fun a γ => goubinPhi a γ ^^^ a)
  · exact safe_second (fun b γ => γ ^^^ b)
  · exact safe_mixed (· ^^^ ·)
  · exact safe_mixed goubinPhi
  · exact safe_b2a _ goubinB2AFn_eq

private def samples (enc : Encoding 2 (BitVec k)) (first : Binary k)
    (he : ∀ x : Fin 2 → BitVec k, ∀ s, enc.decode x = s ↔ x 0 = first s (x 1))
    (s : Fin 1 → BitVec k) :
    (BitVec k × BitVec k) ≃ (((i : Fin 1) → enc.Sharing (s i)) × (Fin 1 → BitVec k)) where
  toFun p := (fun i => ⟨![first (s i) p.1, p.1], (he _ _).mpr rfl⟩, fun _ => p.2)
  invFun p := ((p.1 0).1 1, p.2 0)
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => ?_)
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      funext j
      fin_cases j
      · exact ((he _ _).mp (p.1 0).property).symm
      · rfl
    · rw [Subsingleton.elim i 0]

private theorem secure_of_safe {first : Binary k} (enc : Encoding 2 (BitVec k))
    (he : ∀ x : Fin 2 → BitVec k, ∀ s, enc.decode x = s ↔ x 0 = first s (x 1))
    (body : BuildM (wordSignature k) 3 (List (List WireId)))
    (hs : SafeState first body.run'.2) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) enc 1 := by
  apply isProbingSecure_one_of_wire
  intro w s s'
  let e := samples enc first he s
  let e' := samples enc first he s'
  have exists_match (w : Option (Wire 3 body.run'.2.size)) :
      ∃ d : Equiv.Perm (BitVec k × BitVec k), ∀ z,
        (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k)
          (fun i => ((e' (d z)).1 i).1) (e' (d z)).2 w =
        (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k)
          (fun i => ((e z).1 i).1) (e z).2 w := by
    cases w with
    | none => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | some w =>
      have hw : Wire.toId w < 3 + body.run'.2.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      obtain ⟨d, hd⟩ := (hs _ hw (s 0) (s' 0)).exists_equiv
      refine ⟨d, fun z => ?_⟩
      rw [← resolve_toId w, Word.wire_val, Word.wire_val]
      have input (t : Fin 1 → BitVec k) (p : BitVec k × BitVec k) :
          (fun i => ((samples enc first he t p).1 i).1) = fun _ => ![first (t 0) p.1, p.1] := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      dsimp only [e, e']
      rw [input, input]
      exact hd z
  obtain ⟨d, hd⟩ := exists_match w
  apply sameDist_of_equiv (e.symm.trans (d.trans e'))
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact hd z

/-- Goubin's conversion is first-order probing secure for each word size. -/
theorem goubinB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1 := by
  apply secure_of_safe _ _ (goubinB2ABody k) (goubinB2A_safe k)
  intro x s
  simp only [xorEncoding, xorSum_two]
  exact ⟨fun h => by rw [← h]; simp [BitVec.xor_assoc],
    fun h => by rw [h]; simp [BitVec.xor_assoc]⟩

/-- For inputs that agree on the simulator's shares, each tape for the first input
has a matching tape for the second input with the same probed values. -/
private theorem exists_rand_of_simulatable {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R]
    [DecidableEq V] {G : Gadget ι κ nI nO V R W} {P : Finset W} {S : ι → Finset (Fin nI)}
    (h : Simulatable (G.obs P) S) {x x' : ι → Fin nI → V} (hx : AgreeOn S x x') (r : R) :
    ∃ r', ∀ w ∈ P, G.wire w x' r' = G.wire w x r := by
  obtain ⟨e, he⟩ := (h x x' hx).exists_equiv
  exact ⟨e r, fun w hw => congrFun (he r) ⟨w, hw⟩⟩

/-- A set with at most one element does not contain two different elements. -/
private theorem not_mem_or_of_card_le_one {α : Type*} {B : Finset α} (hB : B.card ≤ 1)
    {a b : α} (hab : a ≠ b) : a ∉ B ∨ b ∉ B := by
  by_contra h
  push Not at h
  exact hab (Finset.card_le_one.mp hB a h.1 b h.2)

/-- At widths of at least two bits, the two-share conversion fails NI at order one. -/
theorem goubinB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinB2A k).toGadget (wordInterp k)) 1 := by
  intro h
  let G := (goubinB2A k).toGadget (wordInterp k)
  have out (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
      G.wire (G.out 0 0) x γ = (x 0 0 ^^^ x 0 1) - x 0 1 :=
    congrFun (goubinB2A_output k x γ) 0
  obtain ⟨S, hS, hsim⟩ := h {G.out 0 0} (by simp)
  have eq (x x' : Fin 1 → Fin 2 → BitVec k) (hx : AgreeOn S x x') :
      (x' 0 0 ^^^ x' 0 1) - x' 0 1 = (x 0 0 ^^^ x 0 1) - x 0 1 := by
    obtain ⟨γ, hγ⟩ := exists_rand_of_simulatable hsim hx (fun _ => 0)
    exact (out x' γ).symm.trans ((hγ _ (by simp)).trans (out x _))
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rcases not_mem_or_of_card_le_one (hS 0) (show (0 : Fin 2) ≠ 1 by decide) with hm | hm
  · have e := eq (fun _ => ![0, 0]) (fun _ => ![1, 0]) (by
      intro i j hj
      rw [Subsingleton.elim i 0] at hj
      have : j = 1 := by
        have : j ≠ 0 := fun e => hm (e ▸ hj)
        omega
      subst j
      rfl)
    have e := congrArg BitVec.toNat (show (1 : BitVec k) = 0 by simpa using e)
    simp [Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega)] at e
  · have e := eq (fun _ => ![1, 0]) (fun _ => ![1, 1]) (by
      intro i j hj
      rw [Subsingleton.elim i 0] at hj
      have : j = 0 := by
        have : j ≠ 1 := fun e => hm (e ▸ hj)
        omega
      subst j
      rfl)
    have e : (0 : BitVec k) - 1 = 1 := by simpa using e
    have e : (1 : BitVec k) + 1 = 0 := by
      calc (1 : BitVec k) + 1 = (0 - 1) + 1 := by rw [e]
        _ = 0 := BitVec.sub_add_cancel _ _
    have e := congrArg BitVec.toNat e
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
      Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at e

/-! ### Arithmetic to Boolean -/

/-- The carry recursion of Goubin: `u 0 = 0` and
`u (i + 1) = 2 * ((u i ∧ (A ⊕ r)) ⊕ (A ∧ r))`. -/
def goubinU (A r : BitVec k) : ℕ → BitVec k
  | 0 => 0
  | i + 1 => ((goubinU A r i &&& (A ^^^ r)) ^^^ (A &&& r)) <<< 1

/-- After any `m` steps with `k ≤ m + 1`, the recursion gives the carries of the addition. -/
theorem add_eq_xor_goubinU (A r : BitVec k) (m : ℕ) (hm : k ≤ m + 1) :
    A + r = A ^^^ r ^^^ goubinU A r m := by
  have carry (i n : ℕ) (hi : i < k) (hin : i ≤ n) :
      (goubinU A r n).getLsbD i = BitVec.carry i A r false := by
    induction i generalizing n with
    | zero => cases n <;> simp [goubinU]
    | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [goubinU, BitVec.getLsbD_shiftLeft, carry_succ_eq_majority]
        simp [hi, ih n (by omega) (by omega)]
        cases A.getLsbD i <;> cases r.getLsbD i <;>
          cases BitVec.carry i A r false <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_add_eq_carry _ _ i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    carry i m hi (by omega)]

/-- The loop of Goubin's arithmetic to Boolean conversion as a function. -/
def goubinA2BLoop (A r Ω : BitVec k) : ℕ → BitVec k → BitVec k
  | 0, T => T
  | i + 1, T => goubinA2BLoop A r Ω i ((((T &&& r) ^^^ Ω) ^^^ (T &&& A)) <<< 1)

/-- The result of Goubin's arithmetic to Boolean conversion as a function. -/
def goubinA2BFn (A r γ : BitVec k) : BitVec k :=
  let T := γ <<< 1
  let Ω := (γ &&& (γ ^^^ r)) ^^^ ((γ ^^^ (T ^^^ A)) &&& r) ^^^ (T &&& A)
  (T ^^^ A) ^^^ goubinA2BLoop A r Ω (k - 1) T

private theorem goubinOmega_eq (A r γ T : BitVec k) :
    (γ &&& (γ ^^^ r)) ^^^ ((γ ^^^ (T ^^^ A)) &&& r) ^^^ (T &&& A) =
      γ ^^^ (T &&& (A ^^^ r)) ^^^ (A &&& r) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases A[i] <;> cases r[i] <;> cases γ[i] <;> cases T[i] <;> rfl

private theorem goubinStep_eq (A r γ T U : BitVec k) :
    (((U ^^^ T) &&& r) ^^^ (γ ^^^ (T &&& (A ^^^ r)) ^^^ (A &&& r))) ^^^
      ((U ^^^ T) &&& A) = ((U &&& (A ^^^ r)) ^^^ (A &&& r)) ^^^ γ := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases A[i] <;> cases r[i] <;> cases γ[i] <;> cases T[i] <;> cases U[i] <;> rfl

/-- The loop keeps the invariant `T = u ⊕ 2γ`. -/
theorem goubinA2BLoop_eq (A r γ : BitVec k) (i m : ℕ) :
    goubinA2BLoop A r (γ ^^^ ((γ <<< 1) &&& (A ^^^ r)) ^^^ (A &&& r)) i
        (goubinU A r m ^^^ (γ <<< 1)) =
      goubinU A r (m + i) ^^^ (γ <<< 1) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [goubinA2BLoop, goubinStep_eq, BitVec.shiftLeft_xor_distrib,
      show m + (i + 1) = m + 1 + i by omega]
    exact ih (m + 1)

/-- The result does not depend on the random value `γ`. -/
theorem goubinA2BFn_eq (A r γ : BitVec k) : goubinA2BFn A r γ = (A + r) ^^^ r := by
  have hl := goubinA2BLoop_eq A r γ (k - 1) 0
  rw [goubinU, Nat.zero_add] at hl
  simp at hl
  unfold goubinA2BFn
  dsimp only
  rw [goubinOmega_eq, hl, add_eq_xor_goubinU A r (k - 1) (by omega)]
  have shuffle (a b c : BitVec k) : a ^^^ b ^^^ c ^^^ b = a ^^^ c := by
    rw [BitVec.xor_comm (a ^^^ b) c, BitVec.xor_assoc c, BitVec.xor_assoc a]
    simp [BitVec.xor_comm]
  rw [BitVec.xor_comm (γ <<< 1), ← BitVec.xor_assoc, shuffle, shuffle]

/-- The loop of the arithmetic to Boolean conversion as a program. -/
def goubinA2BLoopM (a r ω : WireId) :
    ℕ → WireId → BuildM (wordSignature k) (1 * 2 + 1) WireId
  | 0, t => pure t
  | i + 1, t => do
      let g ← Word.and t r
      let g ← Word.xor g ω
      let t ← Word.and t a
      let g ← Word.xor g t
      let t ← Word.shl g 1
      goubinA2BLoopM a r ω i t

/-- The program of Goubin's arithmetic to Boolean conversion.
The inputs are the arithmetic shares `A` and `r`. The outputs are the Boolean shares `x'`
and `r`. -/
def goubinA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.shl γ 1
  let x ← Word.xor γ r
  let ω ← Word.and γ x
  let x ← Word.xor t a
  let g ← Word.xor γ x
  let g ← Word.and g r
  let ω ← Word.xor ω g
  let g ← Word.and t a
  let ω ← Word.xor ω g
  let t ← goubinA2BLoopM a r ω (k - 1) t
  let x ← Word.xor x t
  pure [[x, r]]

/-- The circuit of Goubin's arithmetic to Boolean conversion. -/
def goubinA2B (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinA2BBody k)

private def initialA2B (k : ℕ) : Word.State k 3 :=
  let s := (freshRand 2 (BuildState.empty (wordSignature k) 3)).2
  let s := (Word.shl 2 1 s).2
  let s := (Word.xor 2 1 s).2
  let s := (Word.and 2 4 s).2
  let s := (Word.xor 3 0 s).2
  let s := (Word.xor 2 6 s).2
  let s := (Word.and 7 1 s).2
  let s := (Word.xor 5 8 s).2
  let s := (Word.and 3 0 s).2
  (Word.xor 9 10 s).2

private def omegaA2B (a b γ : BitVec k) : BitVec k :=
  γ ^^^ ((γ <<< 1) &&& (a ^^^ b)) ^^^ (a &&& b)

private def initialValues (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ, fun _ _ γ => γ <<< 1,
   fun _ b γ => γ ^^^ b, fun _ b γ => γ &&& (γ ^^^ b), fun a _ γ => (γ <<< 1) ^^^ a,
   fun a _ γ => γ ^^^ ((γ <<< 1) ^^^ a), fun a b γ => (γ ^^^ ((γ <<< 1) ^^^ a)) &&& b,
   fun a b γ => γ ^^^ (((γ <<< 1) ^^^ a) &&& b),
   fun a _ γ => (γ <<< 1) &&& a, omegaA2B]

private theorem initialA2B_values (a b γ : BitVec k) :
    Values (initialA2B k) (triple a b γ) ((initialValues k).map (fun f => f a b γ)) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := goubin_inputs s rfl (fun _ => ![a,b]) (fun _ => γ)
  have h := h.gate (.shl 1) [2] rfl (by simp)
  have h := h.gate .xor [2,1] rfl (by simp)
  have h := h.gate .and [2,4] rfl (by simp)
  have h := h.gate .xor [3,0] rfl (by simp)
  have h := h.gate .xor [2,6] rfl (by simp)
  have h := h.gate .and [7,1] rfl (by simp)
  have h := h.gate .xor [5,8] rfl (by simp)
  have h := h.gate .and [3,0] rfl (by simp)
  have h := h.gate .xor [9,10] rfl (by simp)
  have he (t : BitVec k) :
      γ ^^^ ((t ^^^ a) &&& b) = (γ &&& (γ ^^^ b)) ^^^ ((γ ^^^ (t ^^^ a)) &&& b) := by
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and]
    cases a[i] <;> cases b[i] <;> cases γ[i] <;> cases t[i] <;> rfl
  simp only [initialValues, List.map_cons, List.map_nil, omegaA2B,
    ← goubinOmega_eq, he]
  exact h

/-- A bit that masks itself with a function of the previous bit gives a permutation. -/
private theorem triangular_bij (f : BitVec k → BitVec k)
    (h : ∀ (x y : BitVec k) (i : ℕ),
      (x <<< 1).getLsbD i = (y <<< 1).getLsbD i →
      (f x).getLsbD i = (f y).getLsbD i → x.getLsbD i = y.getLsbD i) :
    Function.Bijective f := by
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  induction i with
  | zero => exact h x y 0 (by simp) (by rw [he])
  | succ i ih => exact h x y (i+1) (by simp [ih (by omega)]) (by rw [he])

private theorem safe_triangular (f : Ternary k)
    (h : ∀ a b, Function.Bijective (f a b)) : Safe (· - ·) f :=
  safe_of_pair (fun _ b => b) f (fun _ => Function.bijective_id) h (fun _ y => y)

private theorem initialA2B_safe (k : ℕ) : SafeState (· - ·) (initialA2B k) := by
  apply safe_list (initialValues k) initialA2B_values
  intro f hf
  simp only [initialValues, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safe_first sub_bij (fun a _ => a)
  · exact safe_second (fun b _ => b)
  · exact safe_second (fun _ γ => γ)
  · exact safe_second (fun _ γ => γ <<< 1)
  · exact safe_second (fun b γ => γ ^^^ b)
  · exact safe_second (fun b γ => γ &&& (γ ^^^ b))
  · exact safe_first sub_bij (fun a γ => (γ <<< 1) ^^^ a)
  · exact safe_first sub_bij (fun a γ => γ ^^^ ((γ <<< 1) ^^^ a))
  · refine safe_of_pair (fun _ b => b) (fun a _ γ => γ ^^^ ((γ <<< 1) ^^^ a))
      (fun _ => Function.bijective_id) ?_ (fun b g => g &&& b)
    intro a b
    apply triangular_bij
    intro x y i h
    simp only [BitVec.getLsbD_xor, h, Bool.xor_left_inj, imp_self]
  · apply safe_triangular
    intro a b
    apply triangular_bij
    intro x y i h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, h, Bool.xor_left_inj, imp_self]
  · exact safe_first sub_bij (fun a γ => (γ <<< 1) &&& a)
  · apply safe_triangular
    intro a b
    apply triangular_bij
    intro x y i h
    simp only [omegaA2B, BitVec.getLsbD_xor, BitVec.getLsbD_and, h, Bool.xor_left_inj, imp_self]

private def tempA2B (n : ℕ) (a b γ : BitVec k) : BitVec k :=
  goubinU a b n ^^^ (γ <<< 1)

private theorem safe_tempA2B (n : ℕ) (u : Binary k)
    (hu : ∀ s, Function.Bijective (fun b => u (s - b) b)) (post : Binary k) :
    Safe (· - ·) (fun a b γ => post (u a b) (tempA2B n a b γ)) := by
  let c (a b : BitVec k) := match n with
    | 0 => 0
    | m + 1 => (goubinU a b m &&& (a ^^^ b)) ^^^ (a &&& b)
  have hc (a b γ : BitVec k) : tempA2B n a b γ = (c a b ^^^ γ) <<< 1 := by
    simp only [tempA2B, c, BitVec.shiftLeft_xor_distrib]
    cases n <;> simp [goubinU]
  simp only [hc]
  exact safe_of_pair u (fun a b γ => c a b ^^^ γ) hu (fun _ _ => xor_bij _)
    (fun t g => post t (g <<< 1))

private theorem SafeState.step {first : Binary k} {s t : Word.State k 3} {d : ℕ}
    (hs : SafeState first s) (h : Word.Step s t 1 0 d) {f : Ternary k}
    (hf : Safe first f) (he : ∀ a b γ, valAt t (triple a b γ) (3 + s.size) = f a b γ) :
    SafeState first t := by
  intro i hi
  rw [h.size] at hi
  by_cases he' : i < 3 + s.size
  · simp only [h.old _ _ he']
    exact hs i he'
  · rw [show i = 3 + s.size by omega]
    simp only [he]
    exact hf

private theorem valAt_a (s : Word.State k 3) (a b γ : BitVec k) :
    valAt s (triple a b γ) 0 = a :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => γ) 0 0

private theorem valAt_b (s : Word.State k 3) (a b γ : BitVec k) :
    valAt s (triple a b γ) 1 = b :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => γ) 0 1

private def halfStepA2B (n : ℕ) (a b γ : BitVec k) :=
  (tempA2B n a b γ &&& b) ^^^ omegaA2B a b γ

private def fullStepA2B (n : ℕ) (a b γ : BitVec k) :=
  halfStepA2B n a b γ ^^^ (tempA2B n a b γ &&& a)

private theorem halfStep_safe (n : ℕ) : Safe (k := k) (· - ·) (halfStepA2B n) := by
  apply safe_triangular
  intro a b
  apply triangular_bij
  intro x y i h
  simp only [halfStepA2B, tempA2B, omegaA2B, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    h, Bool.xor_left_inj, Bool.xor_right_inj, imp_self]

private theorem fullStep_eq (n : ℕ) (a b γ : BitVec k) :
    fullStepA2B n a b γ = ((goubinU a b n &&& (a ^^^ b)) ^^^ (a &&& b)) ^^^ γ :=
  goubinStep_eq a b γ (γ <<< 1) (goubinU a b n)

private theorem fullStep_safe (n : ℕ) : Safe (k := k) (· - ·) (fullStepA2B n) := by
  apply safe_triangular
  intro a b
  have he := funext (fullStep_eq n a b)
  rw [he]
  exact xor_bij _

private theorem loopA2B_run (m n : ℕ) (s : Word.State k 3) (t : WireId)
    (hs : SafeState (· - ·) s) (ht : t < 3 + s.size) (hw : 11 < 3 + s.size)
    (vt : ∀ a b γ, valAt s (triple a b γ) t = tempA2B n a b γ)
    (vw : ∀ a b γ, valAt s (triple a b γ) 11 = omegaA2B a b γ) :
    ∃ z u, goubinA2BLoopM 0 1 11 m t s = (z,u) ∧ Word.Step s u (5*m) 0 (2*m) ∧
      z < 3 + u.size ∧ SafeState (· - ·) u ∧
      ∀ a b γ, valAt u (triple a b γ) z = tempA2B (n + m) a b γ := by
  induction m generalizing n t s with
  | zero => exact ⟨t, s, rfl, Word.Step.refl _, ht, hs, vt⟩
  | succ m ih =>
    have hb : 1 < 3 + s.size := by omega
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s ht hb
    have a₁ (a b γ : BitVec k) :
        valAt s₁ (triple a b γ) (3 + s.size) = tempA2B n a b γ &&& b := by
      rw [v₁, vt, valAt_b]
    have hs₁ := hs.step h₁ (safe_tempA2B n (fun _ b => b) (fun _ => Function.bijective_id)
      (fun b u => u &&& b)) a₁
    obtain ⟨s₂, e₂, h₂, v₂⟩ := Word.run_xor s₁ h₁.last (h₁.valid hw)
    have a₂ (a b γ : BitVec k) :
        valAt s₂ (triple a b γ) (3 + s₁.size) = halfStepA2B n a b γ := by
      rw [v₂, a₁, h₁.old _ _ hw, vw]
      rfl
    have hs₂ := hs₁.step h₂ (halfStep_safe n) a₂
    have h₁₂ := h₁.trans h₂
    have ha : 0 < 3 + s₂.size := by omega
    obtain ⟨s₃, e₃, h₃, v₃⟩ := Word.run_and s₂ (h₁₂.valid ht) ha
    have a₃ (a b γ : BitVec k) :
        valAt s₃ (triple a b γ) (3 + s₂.size) = tempA2B n a b γ &&& a := by
      rw [v₃, h₁₂.old _ _ ht, vt, valAt_a]
    have hs₃ := hs₂.step h₃ (safe_tempA2B n (fun a _ => a) sub_bij
      (fun a u => u &&& a)) a₃
    obtain ⟨s₄, e₄, h₄, v₄⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have a₄ (a b γ : BitVec k) :
        valAt s₄ (triple a b γ) (3 + s₃.size) = fullStepA2B n a b γ := by
      rw [v₄, h₃.old _ _ h₂.last, a₂, a₃]
      rfl
    have hs₄ := hs₃.step h₄ (fullStep_safe n) a₄
    obtain ⟨s₅, e₅, h₅, v₅⟩ := Word.run_shl s₄ h₄.last 1
    have a₅ (a b γ : BitVec k) :
        valAt s₅ (triple a b γ) (3 + s₄.size) = tempA2B (n+1) a b γ := by
      rw [v₅, a₄, fullStep_eq, BitVec.shiftLeft_xor_distrib]
      rfl
    have hs₅ := hs₄.step h₅ (safe_tempA2B (n+1) (fun _ b => b)
      (fun _ => Function.bijective_id) (fun _ u => u)) a₅
    have h := ((h₁₂.trans h₃).trans h₄).trans h₅
    obtain ⟨z, u, eu, hu, hz, hsu, vu⟩ :=
      ih (n + 1) s₅ _ hs₅ h₅.last (h.valid hw) a₅
        (fun a b γ => (h.old _ _ hw).trans (vw a b γ))
    refine ⟨z, u, ?_, (h.trans hu).cast (by omega) rfl (by omega), hz, hsu, ?_⟩
    · simp only [goubinA2BLoopM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, eu]
    · rw [show n + (m+1) = n+1 + m by omega]
      exact vu

private theorem finalA2B_eq (a b γ : BitVec k) :
    (γ <<< 1) ^^^ a ^^^ tempA2B (k-1) a b γ = (a + b) ^^^ b := by
  have hl := goubinA2BLoop_eq a b γ (k-1) 0
  rw [goubinU, Nat.zero_add] at hl
  simp at hl
  have he := goubinA2BFn_eq a b γ
  unfold goubinA2BFn at he
  dsimp only at he
  rw [goubinOmega_eq, hl] at he
  exact he

private theorem initialA2B_cont (k : ℕ)
    (cont : WireId → WireId → WireId → BuildM (wordSignature k) (1 * 2 + 1)
      (List (List WireId))) :
    ((do
      let a := 0
      let r := 1
      let γ ← freshRand 2
      let t ← Word.shl γ 1
      let x ← Word.xor γ r
      let ω ← Word.and γ x
      let x ← Word.xor t a
      let g ← Word.xor γ x
      let g ← Word.and g r
      let ω ← Word.xor ω g
      let g ← Word.and t a
      let ω ← Word.xor ω g
      cont x ω t) : BuildM (wordSignature k) (1 * 2 + 1) _).run' =
        cont 6 11 3 (initialA2B k) := by
  let s₀ := BuildState.empty (wordSignature k) (1 * 2 + 1)
  let s₁ := (freshRand 2 s₀).2
  let s₂ := (Word.shl 2 1 s₁).2
  let s₃ := (Word.xor 2 1 s₂).2
  let s₄ := (Word.and 2 4 s₃).2
  let s₅ := (Word.xor 3 0 s₄).2
  let s₆ := (Word.xor 2 6 s₅).2
  let s₇ := (Word.and 7 1 s₆).2
  let s₈ := (Word.xor 5 8 s₇).2
  let s₉ := (Word.and 3 0 s₈).2
  have h₁ : freshRand 2 (BuildState.empty (wordSignature k) (1 * 2 + 1)) = (2, s₁) := rfl
  have h₂ : Word.shl 2 1 s₁ = (3, s₂) := rfl
  have h₃ : Word.xor 2 1 s₂ = (4, s₃) := rfl
  have h₄ : Word.and 2 4 s₃ = (5, s₄) := rfl
  have h₅ : Word.xor 3 0 s₄ = (6, s₅) := rfl
  have h₆ : Word.xor 2 6 s₅ = (7, s₆) := rfl
  have h₇ : Word.and 7 1 s₆ = (8, s₇) := rfl
  have h₈ : Word.xor 5 8 s₇ = (9, s₈) := rfl
  have h₉ : Word.and 3 0 s₈ = (10, s₉) := rfl
  have h₁₀ : Word.xor 9 10 s₉ = (11, initialA2B k) := rfl
  simp only [BuildM.run', BuildM.bind_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

private theorem bodyA2B_split (k : ℕ) :
    (goubinA2BBody k).run' = ((do
      let t ← goubinA2BLoopM (k := k) 0 1 11 (k-1) 3
      let x ← Word.xor 6 t
      pure [[x, 1]]) : BuildM (wordSignature k) (1 * 2 + 1) _) (initialA2B k) := by
  exact initialA2B_cont k (fun x ω t => do
    let t ← goubinA2BLoopM 0 1 ω (k-1) t
    let x ← Word.xor x t
    pure [[x, 1]])

private theorem bodyA2B_run (k : ℕ) :
    ∃ z u, (goubinA2BBody k).run' = ([[z,1]],u) ∧
      u.size = 10 + 5*(k-1) ∧ u.ok = true ∧ u.nextRand = 1 ∧ z < 3 + u.size ∧
      SafeState (· - ·) u ∧ ∀ a b γ, valAt u (triple a b γ) z = (a + b) ^^^ b := by
  let s := initialA2B k
  have vt (a b γ : BitVec k) : valAt s (triple a b γ) 3 = tempA2B 0 a b γ := by
    simp only [tempA2B, goubinU]
    simp
    exact (initialA2B_values a b γ).get 3 (by simp [initialValues])
  have vw (a b γ : BitVec k) : valAt s (triple a b γ) 11 = omegaA2B a b γ :=
    (initialA2B_values a b γ).get 11 (by simp [initialValues])
  have vx (a b γ : BitVec k) : valAt s (triple a b γ) 6 = (γ <<< 1) ^^^ a :=
    (initialA2B_values a b γ).get 6 (by simp [initialValues])
  have sz : s.size = 9 := rfl
  have hx : 6 < 3 + s.size := by omega
  have ht₀ : 3 < 3 + s.size := by omega
  have hw₀ : 11 < 3 + s.size := by omega
  obtain ⟨t, u, eu, hu, ht, hsu, vu⟩ :=
    loopA2B_run (k-1) 0 s 3 (initialA2B_safe k) ht₀ hw₀ vt vw
  obtain ⟨v, ev, hv, vv⟩ := Word.run_xor u (hu.valid hx) ht
  have vz (a b γ : BitVec k) :
      valAt v (triple a b γ) (3 + u.size) = (a + b) ^^^ b := by
    rw [vv, hu.old _ _ hx, vx, vu, Nat.zero_add, finalA2B_eq]
  have safe : Safe (k := k) (· - ·) (fun a b _ => (a + b) ^^^ b) :=
    safe_output _ (· ^^^ ·) xor_bij (by intro s b γ; simp)
  refine ⟨3 + u.size, v, ?_, ?_, ?_, ?_, hv.last, hsu.step hv safe vz, vz⟩
  · rw [bodyA2B_split]
    simp only [s] at eu
    simp only [BuildM.bind_apply, eu, ev, BuildM.pure_apply]
  · rw [hv.size, hu.size, sz]
    omega
  · rw [hv.ok, hu.ok]
    rfl
  · rw [hv.rand, hu.rand]
    rfl

theorem goubinA2B_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BBody k) = true := by
  obtain ⟨z, u, e, _, ok, rand, hz, _, _⟩ := bodyA2B_run k
  apply Word.buildOk_single e ok rand _ rfl
  simp [Word.Valid, show z < 3 + u.size from hz]
  exact Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right _ _)

/-- At positive width the count `10 + 5 * (k - 1)` simplifies to `5 * k + 5` gates. -/
theorem goubinA2B_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).size = 5 * k + 5 := by
  obtain ⟨z, u, e, h, _⟩ := bodyA2B_run k
  change (goubinA2BBody k).run'.2.size = _
  rw [e]
  change u.size = _
  omega

/-- The value of the output shares. -/
theorem goubinA2B_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinA2B k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  obtain ⟨z, u, e, _, _, _, _, _, vz⟩ := bodyA2B_run k
  have he : inputs x γ = triple (x 0 0) (x 0 1) (γ 0) := by
    have hx : x = fun _ => ![x 0 0, x 0 1] := by
      funext i j
      rw [Subsingleton.elim i 0]
      fin_cases j <;> rfl
    have hγ : γ = fun _ => γ 0 := by funext i; rw [Subsingleton.elim i 0]
    exact congrArg₂ inputs hx hγ
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x γ 0).trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, he, vz, valAt_b]
  rfl

/-- Correctness: the conversion keeps the secret. -/
theorem goubinA2B_implements (k : ℕ) :
    Implements ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro x γ i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [goubinA2B_output k x γ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- Goubin's arithmetic to Boolean conversion is first-order probing secure for each word
size. -/
theorem goubinA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply secure_of_safe (first := (· - ·)) _ _ (goubinA2BBody k)
  · obtain ⟨z, u, e, _, _, _, _, hs, _⟩ := bodyA2B_run k
    rw [e]
    exact hs
  · intro x s
    simp only [addEncoding, Fin.sum_univ_two, eq_sub_iff_add_eq]

/-! ### The strongly non-interfering variant -/

/-- The program of Coron's variant (CHES 2017, Algorithm 1).
A refresh of the two input shares comes first. -/
def goubinSNIBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 2) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let s ← freshRand (randId 1 2 0)
  let a₁ ← Word.xor x₁ s
  let a₂ ← Word.xor x₂ s
  let r ← freshRand (randId 1 2 0)
  let w ← Word.xor r a₂
  let p ← Word.psi a₁ w
  let u ← Word.xor a₁ p
  let q ← Word.psi a₁ r
  let A₁ ← Word.xor u q
  pure [[A₁, a₂]]

/-- The circuit of Coron's variant. -/
def goubinSNI (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 2 (goubinSNIBody k)

theorem goubinSNI_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 2 (goubinSNIBody k) = true := by
  rfl

theorem goubinSNI_size (k : ℕ) : (goubinSNI k).size = 9 := by
  rfl

private theorem goubinSNI_output_eq (a b r : BitVec k) :
    a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r = (a ^^^ b) - b := by
  rw [show a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r = goubinB2AFn a b r by
    unfold goubinB2AFn
    ac_rfl]
  exact goubinB2AFn_eq _ _ _

private theorem goubinSNI_values (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 2 → BitVec k) :
    let a := x 0 0 ^^^ ρ 0
    let b := x 0 1 ^^^ ρ 0
    let r := ρ 1
    let w := r ^^^ b
    Values (goubinSNIBody k).run'.2 (inputs x ρ)
      [x 0 0, x 0 1, ρ 0, r, a, b, w, a ^^^ w, goubinPhi a w, a ^^^ goubinPhi a w,
       a ^^^ r, goubinPhi a r, a ^^^ goubinPhi a w ^^^ goubinPhi a r] := by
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

/-- Correctness: the conversion keeps the secret. -/
theorem goubinSNI_implements (k : ℕ) :
    Implements ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  change Fin 2 → BitVec k at ρ
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  let a := x 0 0 ^^^ ρ 0
  let b := x 0 1 ^^^ ρ 0
  have out : ((goubinSNI k).toGadget (wordInterp k)).output x ρ 0 =
      ![a ^^^ goubinPhi a (ρ 1 ^^^ b) ^^^ goubinPhi a (ρ 1), b] :=
    Values.output (goubinSNIBody k) (goubinSNI_values x ρ) 12 5 rfl (by simp) (by simp)
  rw [out]
  simp only [addEncoding, xorEncoding, Fin.sum_univ_two, xorSum_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [goubinSNI_output_eq, BitVec.sub_add_cancel]
  rw [show a ^^^ b = x 0 0 ^^^ x 0 1 ^^^ (ρ 0 ^^^ ρ 0) by unfold a b; ac_rfl]
  simp

private theorem safe_refresh {f : Ternary k} (h : Safe (· ^^^ ·) f) :
    Simulatable (fun (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 2 → BitVec k) =>
      f (x 0 0 ^^^ ρ 0) (x 0 1 ^^^ ρ 0) (ρ 1)) (fun _ => ∅) := by
  intro x y _
  let e (z : Fin 1 → Fin 2 → BitVec k) :=
    (finTwoArrowEquiv (BitVec k)).trans
      ((Equiv.ofBijective _ (xor_bij (z 0 1))).prodCongr (Equiv.refl (BitVec k)))
  have he (z : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 2 → BitVec k) :
      z 0 0 ^^^ z 0 1 ^^^ (e z ρ).1 = z 0 0 ^^^ ρ 0 := by
    change z 0 0 ^^^ z 0 1 ^^^ (z 0 1 ^^^ ρ 0) = _
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc (z 0 1)]
    simp
  obtain ⟨d,hd⟩ := (h (x 0 0 ^^^ x 0 1) (y 0 0 ^^^ y 0 1)).exists_equiv
  apply sameDist_of_equiv ((e x).trans (d.trans (e y).symm))
  intro ρ
  let σ := (e y).symm (d (e x ρ))
  have hs : d (e x ρ) = e y σ := ((e y).apply_symm_apply _).symm
  have eq := hd (e x ρ)
  simp only [hs, he] at eq
  exact eq

private theorem goubinSNI_gate (k : ℕ) (i : Fin 9) :
    Simulatable (((goubinSNI k).toGadget (wordInterp k)).wire (some (.gate i)))
      (fun _ => ∅) := by
  let fs : List (Ternary k) := [fun a _ _ => a, fun _ b _ => b,
    fun _ b r => r ^^^ b, fun a b r => a ^^^ (r ^^^ b),
    fun a b r => goubinPhi a (r ^^^ b), fun a b r => a ^^^ goubinPhi a (r ^^^ b),
    fun a _ r => a ^^^ r, fun a _ r => goubinPhi a r,
    fun a b r => a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r]
  have safe : ∀ f ∈ fs, Safe (· ^^^ ·) f := by
    intro f hf
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact safe_first xor_bij (fun a _ => a)
    · exact safe_second (fun b _ => b)
    · exact safe_second (fun b r => r ^^^ b)
    · exact safe_mixed (· ^^^ ·)
    · exact safe_mixed goubinPhi
    · exact safe_mixed (fun a w => a ^^^ goubinPhi a w)
    · exact safe_first xor_bij (· ^^^ ·)
    · exact safe_first xor_bij goubinPhi
    · exact safe_b2a _ goubinSNI_output_eq
  have hi : i.val < fs.length := i.isLt
  have hw : ((goubinSNI k).toGadget (wordInterp k)).wire (some (.gate i)) =
      fun x (ρ : Fin 2 → BitVec k) => fs[i.val] (x 0 0 ^^^ ρ 0) (x 0 1 ^^^ ρ 0) (ρ 1) := by
    funext x ρ
    change Fin 2 → BitVec k at ρ
    have hv : Values (goubinSNIBody k).run'.2 (inputs x ρ)
        ([x 0 0, x 0 1, ρ 0, ρ 1] ++
          fs.map fun f => f (x 0 0 ^^^ ρ 0) (x 0 1 ^^^ ρ 0) (ρ 1)) := goubinSNI_values x ρ
    have e := Word.wire_val (o := 2) (goubinSNIBody k) x ρ
      (Wire.toId (Wire.gate (inputCount := 1 * 2 + 2)
        (show Fin (goubinSNIBody k).run'.2.size from i)))
    rw [resolve_toId] at e
    refine e.trans ((hv.get (4 + i.val) (by simp; omega)).trans ?_)
    simp only [Nat.add_comm 4 i.val]
    refine (List.getElem_append_right' _ (i := i.val) (by simp; exact hi)).symm.trans ?_
    rw [List.getElem_map]
  rw [hw]
  exact safe_refresh (safe _ (List.getElem_mem hi))

/-- Coron's variant is strongly non-interfering for the order one (CHES 2017, Lemma 1). -/
theorem goubinSNI_isSNI (k : ℕ) : IsSNI ((goubinSNI k).toGadget (wordInterp k)) 1 := by
  apply isSNI_one_of_wire
  · rintro (_ | (i | i))
    · exact ⟨fun _ => ∅, by simp, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
    · cases h : (goubinSNI k).src i with
      | inl p =>
        refine ⟨fun _ => {p.2}, by simp, simulatable_of_pointwise ?_⟩
        intro x y hxy ρ
        rw [MaskedCircuit.toGadget_wire_input_share _ _ _ _ i p h,
          MaskedCircuit.toGadget_wire_input_share _ _ _ _ i p h]
        exact hxy p.1 p.2 (by simp)
      | inr q =>
        refine ⟨fun _ => ∅, by simp, simulatable_of_pointwise ?_⟩
        intro x y _ ρ
        rw [MaskedCircuit.toGadget_wire_input_rand _ _ _ _ i q h,
          MaskedCircuit.toGadget_wire_input_rand _ _ _ _ i q h]
    · exact ⟨fun _ => ∅, by simp, goubinSNI_gate k i⟩
  · intro l j
    rw [Subsingleton.elim l 0]
    fin_cases j
    · exact goubinSNI_gate k 8
    · exact goubinSNI_gate k 1

end Masking
