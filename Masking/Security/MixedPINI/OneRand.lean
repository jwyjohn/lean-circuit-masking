/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Conversions
public import Masking.Security.MixedPINI.Randomness
import Mathlib.Tactic.FinCases

/-!
# First-order conversions with one random word that are 1-SNI

For an order `1 ≤ t`, the conversions of Goubin are `t`-PINI if and only if `k ≤ 1`. This file proves
this characterisation, and it gives small changes of the two conversions that are 1-SNI for each word
size.

A gadget with one input, one output, and two shares that is 1-SNI is PINI for each order. The security
content is 1-SNI. For the orders two and above, the simulator of PINI can request the two share indices.

## The two variants

* `Masking.goubinB2AOneRand`: the shares get the mask `γ` first, and the conversion of Goubin then
  uses the same word `γ`. After a simplification the circuit has 7 gates and one random word, as
  the original circuit. Coron's variant `Masking.goubinSNI` has 9 gates and two random words.
* `Masking.goubinA2BOneRand`: the program is the program of Goubin with two changes. The last gate, an
  XOR, uses the wire 7 (`γ ⊕ (2γ ⊕ A)`) in the place of the wire 6 (`2γ ⊕ A`). The second output is the
  wire 4 (`γ ⊕ r`) in the place of the wire 1 (`r`). All other gates are the same. Thus the outputs are
  `x' ⊕ γ` and `r ⊕ γ`. The change of the last gate is important: in the original program this gate
  gives `x'`, and a probe on it needs the two input shares. The
  two programs have one random word and the same number of gates: `10 + 5 * (k - 1)` with the subtraction
  of natural numbers. This is `5 * k + 5` for `1 ≤ k`, and `10` for `k = 0`.

## The randomness

* For 1-SNI, the random space of a correct conversion with two shares has a multiple of `2 ^ k` elements
  (`Masking.MixedPINI.two_pow_dvd_card_of_isSNI_b2a`,
  `Masking.MixedPINI.two_pow_dvd_card_of_isSNI_a2b`). The random space of each variant has exactly
  `2 ^ k` elements. Thus the two variants have the smallest random space for 1-SNI
  (`Masking.goubinB2AOneRand_card_le`, `Masking.goubinA2BOneRand_card_le`).
* For 1-PINI and `2 ≤ k`, a correct circuit over `wordSignature k` with two shares has at least one
  random word input (`Masking.one_le_randCount_of_isPINI_b2a`,
  `Masking.one_le_randCount_of_isPINI_a2b`). This is not a bound in bits.

The two variants are independent derivations of this project. They are not from a paper that the project
examined. The proofs are for the probing model without glitches and without transitions.

## A separate refresh

A refresh with its own random word before the conversion of Goubin is also sufficient, with two
random words in total: `Masking.goubinB2A_comp_refresh_isSNI`,
`Masking.goubinA2B_comp_refresh_isSNI`.

## Main statements

* `Masking.goubinB2A_isPINI_iff`, `Masking.goubinA2B_isPINI_iff`: for an order `1 ≤ t`, the conversions
  of Goubin are PINI if and only if the word size is at most one.
* `Masking.goubinB2A_isPINI_iff_order`, `Masking.goubinA2B_isPINI_iff_order`: for all orders `t`, the
  condition is `t = 0 ∨ k ≤ 1`.
* `Masking.goubinB2AOneRand_isSNI`, `Masking.goubinA2BOneRand_isSNI`: the variants are 1-SNI.
* `Masking.goubinB2AOneRand_isPINI`, `Masking.goubinA2BOneRand_isPINI`: the variants are PINI for
  each order.
* `Masking.goubinB2AOneRand_card_le`, `Masking.goubinA2BOneRand_card_le`: the variants have the smallest
  random space for 1-SNI.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-! ### The programs -/

/-- The program of the Boolean to arithmetic conversion with one random word.
The inputs are the Boolean shares `x₁` and `x₂`. The outputs are the arithmetic shares
`(x₁ ⊕ x₂) - (x₂ ⊕ γ)` and `x₂ ⊕ γ`. -/
def goubinB2AOneRandBody (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let a ← Word.xor x₁ γ
  let b ← Word.xor x₂ γ
  let u ← Word.sub x₁ γ
  let t ← Word.xor u a
  let v ← Word.xor a x₂
  let w ← Word.sub v x₂
  let A ← Word.xor w t
  pure [[A, b]]

/-- The circuit of the Boolean to arithmetic conversion with one random word. -/
def goubinB2AOneRand (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinB2AOneRandBody k)

/-- The program of the arithmetic to Boolean conversion with one random word. It is the program
`Masking.goubinA2BBody` with two changes. The last gate uses the wire 7 (`γ ⊕ (2γ ⊕ A)`) in the place of
the wire 6 (`2γ ⊕ A`). The second output is the wire 4 (`γ ⊕ r`) in the place of the wire 1 (`r`). -/
def goubinA2BOneRandBody (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.shl γ 1
  let r' ← Word.xor γ r
  let ω ← Word.and γ r'
  let x ← Word.xor t a
  let y ← Word.xor γ x
  let g ← Word.and y r
  let ω ← Word.xor ω g
  let g ← Word.and t a
  let ω ← Word.xor ω g
  let t ← goubinA2BLoopM a r ω (k - 1) t
  let x' ← Word.xor y t
  pure [[x', r']]

/-- The circuit of the arithmetic to Boolean conversion with one random word. -/
def goubinA2BOneRand (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinA2BOneRandBody k)

/-- The program of the arithmetic refresh of two shares: `(A + s, r - s)`. -/
def addRefreshTwoBody (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let s ← freshRand (randId 1 2 0)
  let y₁ ← Word.add (shareId 2 0 0) s
  let y₂ ← Word.sub (shareId 2 0 1) s
  pure [[y₁, y₂]]

/-- The arithmetic refresh of two shares with one random word. -/
def addRefreshTwo (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (addRefreshTwoBody k)

namespace OneRand

open Word (valAt inputs)

/-! ### Distributions with one uniform word -/

private abbrev Ternary (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k

private abbrev triple (a b γ : BitVec k) : Fin 3 → BitVec k :=
  inputs (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ)

/-- For a uniform word `γ`, the distribution of `f a b γ` depends only on the shares in `S`. -/
private def Loc (S : Finset (Fin 2)) (f : Ternary k) : Prop :=
  ∀ a b a' b', (0 ∈ S → a = a') → (1 ∈ S → b = b') → SameDist (f a b) (f a' b')

private theorem same_of_bij {p q : BitVec k → BitVec k} (hp : Function.Bijective p)
    (hq : Function.Bijective q) (g : BitVec k → BitVec k) :
    SameDist (fun γ => g (p γ)) (fun γ => g (q γ)) :=
  ((isUniform_of_bijective hp).sameDist (isUniform_of_bijective hq)).comp g

private theorem loc_none (g : BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc ∅ fun a b γ => g (p a b γ) :=
  fun a b a' b' _ _ => same_of_bij (hp a b) (hp a' b') g

private theorem loc_first (g : BitVec k → BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc {0} fun a b γ => g a (p a b γ) := by
  intro a b a' b' h _
  obtain rfl := h (by simp)
  exact same_of_bij (hp a b) (hp a b') (g a)

private theorem loc_second (g : BitVec k → BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc {1} fun a b γ => g b (p a b γ) := by
  intro a b a' b' _ h
  obtain rfl := h (by simp)
  exact same_of_bij (hp a b) (hp a' b) (g b)

private theorem id_bij (_ _ : BitVec k) : Function.Bijective fun γ : BitVec k => γ :=
  Function.bijective_id

private theorem xor_bij (a : BitVec k) : Function.Bijective (a ^^^ ·) :=
  Function.Involutive.bijective (by intro b; simp [← BitVec.xor_assoc])

private theorem xor_bij' (a : BitVec k) : Function.Bijective (· ^^^ a) :=
  Function.Involutive.bijective (by intro b; simp [BitVec.xor_assoc])

private theorem sub_bij (a : BitVec k) : Function.Bijective (a - ·) :=
  Function.Involutive.bijective (by intro b; simp)

private theorem sub_bij' (a : BitVec k) : Function.Bijective (· - a) :=
  ⟨fun x y h => by simpa using congrArg (· + a) h, fun y => ⟨y + a, by simp⟩⟩

private theorem add_bij (a : BitVec k) : Function.Bijective (a + ·) :=
  ⟨fun _ _ h => add_left_cancel h, fun y => ⟨-a + y, by simp⟩⟩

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

/-! ### The values of the wires -/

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

/-- The initial values: the two shares and the random word. -/
private theorem start_values (s : Word.State k 3) (hs : s.size = 0) (a b γ : BitVec k) :
    Values s (triple a b γ) [a, b, γ] := by
  refine ⟨by simp [hs], fun i hi => ?_⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl | rfl
  · exact Word.valAt_share s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0 0
  · exact Word.valAt_share s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0 1
  · exact Word.valAt_rand s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0

private theorem inputs_eq (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    inputs x ρ = triple (x 0 0) (x 0 1) (ρ 0) := by
  have hx : x = fun _ => ![x 0 0, x 0 1] := by
    funext i j
    rw [Subsingleton.elim i 0]
    fin_cases j <;> rfl
  have hρ : ρ = fun _ => ρ 0 := by funext i; rw [Subsingleton.elim i 0]
  exact congrArg₂ inputs hx hρ

/-- The distribution of each wire depends on at most one share. -/
private def WireLoc (s : Word.State k 3) : Prop :=
  ∀ i, i < 3 + s.size → ∃ S : Finset (Fin 2), S.card ≤ 1 ∧
    Loc S fun a b γ => valAt s (triple a b γ) i

private theorem wireLoc_of_list {s : Word.State k 3} (fs : List (Ternary k))
    (h : ∀ a b γ, Values s (triple a b γ) (fs.map fun f => f a b γ))
    (hs : ∀ f ∈ fs, ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ Loc S f) : WireLoc s := by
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

private theorem WireLoc.step {s t : Word.State k 3} {d : ℕ} (hs : WireLoc s)
    (h : Word.Step s t 1 0 d) {f : Ternary k} {S : Finset (Fin 2)} (hS : S.card ≤ 1)
    (hf : Loc S f) (he : ∀ a b γ, valAt t (triple a b γ) (3 + s.size) = f a b γ) :
    WireLoc t := by
  intro i hi
  rw [h.size] at hi
  by_cases he' : i < 3 + s.size
  · simp only [h.old _ _ he']
    exact hs i he'
  · rw [show i = 3 + s.size by omega]
    simp only [he]
    exact ⟨S, hS, hf⟩

/-! ### The transfer to the gadget -/

private theorem Loc.simulatable {S : Finset (Fin 2)} {f : Ternary k} (h : Loc S f) :
    Simulatable (fun (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) =>
      f (x 0 0) (x 0 1) (ρ 0)) fun _ => S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (h _ _ _ _ (fun h => hx 0 0 h) (fun h => hx 0 1 h)).exists_equiv
  let d := Equiv.funUnique (Fin 1) (BitVec k)
  exact sameDist_of_equiv (d.trans (e.trans d.symm)) fun ρ => he (ρ 0)

section Transfer

variable (body : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)))
  {t : Word.State k 3} {i j : ℕ}

private theorem output_eq (e : body.run' = ([[i, j]], t)) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)).output x ρ 0 =
      ![valAt t (triple (x 0 0) (x 0 1) (ρ 0)) i, valAt t (triple (x 0 0) (x 0 1) (ρ 0)) j] := by
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans ?_
  rw [inputs_eq]
  rfl

/-- The run of a program, if the identifiers of the output wires are known. -/
private theorem run_pair (h : body.run'.1 = [[i, j]]) : body.run' = ([[i, j]], body.run'.2) :=
  Prod.ext h rfl

private theorem wires (h : WireLoc body.run'.2) (w : Option (Wire 3 body.run'.2.size)) :
    ∃ S : Finset (Fin 2), S.card ≤ 1 ∧
      Simulatable (fun x (ρ : Fin 1 → BitVec k) =>
        (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k) x ρ w) fun _ => S := by
  cases w with
  | none => exact ⟨∅, by simp, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
  | some w =>
    have hw : Wire.toId w < 3 + body.run'.2.size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    obtain ⟨S, hS, hs⟩ := h _ hw
    refine ⟨S, hS, ?_⟩
    have he (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
        valAt body.run'.2 (triple (x 0 0) (x 0 1) (ρ 0)) (Wire.toId w) =
          (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k) x ρ (some w) := by
      have h := Word.wire_val (o := 2) body x ρ
        (Wire.toId (show Wire (1 * 2 + 1) body.run'.2.size from w))
      rw [resolve_toId, inputs_eq] at h
      exact h.symm
    exact Eq.mp (congrArg (fun f => Simulatable f fun _ => S)
      (funext fun x => funext fun ρ => he x ρ)) hs.simulatable

private theorem out_simulatable (e : body.run' = ([[i, j]], t)) {S T : Finset (Fin 2)}
    (hi : Loc S fun a b γ => valAt t (triple a b γ) i)
    (hj : Loc T fun a b γ => valAt t (triple a b γ) j) (l : Fin 2) :
    let G := (MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)
    Simulatable (G.wire (G.out 0 l)) fun _ => if l = 0 then S else T := by
  intro G
  have h (l : Fin 2) : G.wire (G.out 0 l) = fun x (ρ : Fin 1 → BitVec k) =>
      (![valAt t (triple (x 0 0) (x 0 1) (ρ 0)) i,
        valAt t (triple (x 0 0) (x 0 1) (ρ 0)) j] : Fin 2 → BitVec k) l :=
    funext fun x => funext fun ρ => congrFun (output_eq body e x ρ) l
  rw [h]
  fin_cases l
  · exact hi.simulatable
  · exact hj.simulatable

private theorem sni (e : body.run' = ([[i, j]], t)) (h : WireLoc t)
    (hi : Loc ∅ fun a b γ => valAt t (triple a b γ) i)
    (hj : Loc ∅ fun a b γ => valAt t (triple a b γ) j) :
    IsSNI ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) 1 := by
  obtain rfl : body.run'.2 = t := congrArg Prod.snd e
  apply isSNI_one_of_wire
  · intro w
    obtain ⟨S, hS, hs⟩ := wires body h w
    exact ⟨fun _ => S, fun _ => hS, hs⟩
  · intro l m
    rw [Subsingleton.elim l 0]
    simpa using out_simulatable body e hi hj m

private theorem pini (e : body.run' = ([[i, j]], t)) (h : WireLoc t)
    (hi : Loc {0} fun a b γ => valAt t (triple a b γ) i)
    (hj : Loc {1} fun a b γ => valAt t (triple a b γ) j) :
    IsPINI ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) 1 := by
  obtain rfl : body.run'.2 = t := congrArg Prod.snd e
  refine isPINI_one_of_wire _ (fun w => wires body h w) fun l => ?_
  have hs := out_simulatable body e hi hj l
  fin_cases l <;> exact hs

end Transfer

/-! ### Boolean to arithmetic -/

private def originalB2A (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ, fun a _ γ => a ^^^ γ,
   fun a _ γ => (a ^^^ γ) - γ, fun a _ γ => ((a ^^^ γ) - γ) ^^^ a, fun _ b γ => γ ^^^ b,
   fun a b γ => a ^^^ (γ ^^^ b), fun a b γ => (a ^^^ (γ ^^^ b)) - (γ ^^^ b), goubinB2AFn]

private theorem originalB2A_values (a b γ : BitVec k) :
    Values (goubinB2ABody k).run'.2 (triple a b γ)
      ((originalB2A k).map fun f => f a b γ) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b γ
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .sub [3, 2] rfl (by simp)
  have h := h.gate .xor [4, 0] rfl (by simp)
  have h := h.gate .xor [2, 1] rfl (by simp)
  have h := h.gate .xor [0, 6] rfl (by simp)
  have h := h.gate .sub [7, 6] rfl (by simp)
  exact h.gate .xor [8, 5] rfl (by simp)

private def variantB2A (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ, fun a _ γ => a ^^^ γ, fun _ b γ => b ^^^ γ,
   fun a _ γ => a - γ, fun a _ γ => (a - γ) ^^^ (a ^^^ γ), fun a b γ => a ^^^ γ ^^^ b,
   fun a b γ => (a ^^^ γ ^^^ b) - b,
   fun a b γ => ((a ^^^ γ ^^^ b) - b) ^^^ ((a - γ) ^^^ (a ^^^ γ))]

private theorem variantB2A_values (a b γ : BitVec k) :
    Values (goubinB2AOneRandBody k).run'.2 (triple a b γ)
      ((variantB2A k).map fun f => f a b γ) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b γ
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .xor [1, 2] rfl (by simp)
  have h := h.gate .sub [0, 2] rfl (by simp)
  have h := h.gate .xor [5, 3] rfl (by simp)
  have h := h.gate .xor [3, 1] rfl (by simp)
  have h := h.gate .sub [7, 1] rfl (by simp)
  exact h.gate .xor [8, 6] rfl (by simp)

/-- The first output share is Goubin's result for the masked shares `a ⊕ γ` and `b ⊕ γ`. -/
private theorem variantB2A_eq (a b γ : BitVec k) :
    ((a ^^^ γ ^^^ b) - b) ^^^ ((a - γ) ^^^ (a ^^^ γ)) = (a ^^^ b) - (b ^^^ γ) := by
  have h := goubinB2AFn_eq (a ^^^ γ) (b ^^^ γ) γ
  have e₁ : γ ^^^ (b ^^^ γ) = b := by
    rw [BitVec.xor_comm b, ← BitVec.xor_assoc]
    simp
  have e₂ : a ^^^ γ ^^^ γ = a := by simp [BitVec.xor_assoc]
  have e₃ : a ^^^ γ ^^^ (b ^^^ γ) = a ^^^ b := by
    rw [BitVec.xor_assoc, e₁]
  rw [goubinB2AFn, e₁, goubinPhi, goubinPhi, e₂, e₃] at h
  exact h

private theorem variantB2A_out_bij (a b : BitVec k) :
    Function.Bijective fun γ : BitVec k => (a ^^^ b) - (b ^^^ γ) :=
  (sub_bij (a ^^^ b)).comp (xor_bij b)

private theorem variantB2A_loc (k : ℕ) : WireLoc (goubinB2AOneRandBody k).run'.2 := by
  refine wireLoc_of_list (variantB2A k) variantB2A_values fun f hf => ?_
  simp only [variantB2A, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0}, by simp, loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨{1}, by simp, loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a _ => xor_bij a⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun _ b => xor_bij b⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a _ => sub_bij a⟩
  · exact ⟨{0}, by simp,
      loc_first (fun a γ => (a - γ) ^^^ (a ^^^ γ)) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a b => (xor_bij' b).comp (xor_bij a)⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a b =>
      (sub_bij' b).comp ((xor_bij' b).comp (xor_bij a))⟩
  · refine ⟨∅, by simp, ?_⟩
    simp only [variantB2A_eq]
    exact loc_none (fun u => u) _ variantB2A_out_bij

private theorem sub_eq_xor (hk : k ≤ 1) (a b : BitVec k) : a - b = a ^^^ b := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · exact Subsingleton.elim _ _
  · revert a b
    decide

private theorem add_eq_xor (hk : k ≤ 1) (a b : BitVec k) : a + b = a ^^^ b := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · exact Subsingleton.elim _ _
  · revert a b
    decide

private theorem originalB2A_out (hk : k ≤ 1) (a b γ : BitVec k) : goubinB2AFn a b γ = a := by
  rw [goubinB2AFn_eq, sub_eq_xor hk]
  simp [BitVec.xor_assoc]

private theorem originalB2A_loc (hk : k ≤ 1) : WireLoc (goubinB2ABody k).run'.2 := by
  refine wireLoc_of_list (originalB2A k) originalB2A_values fun f hf => ?_
  simp only [originalB2A, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0}, by simp, loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨{1}, by simp, loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a _ => xor_bij a⟩
  · exact ⟨{0}, by simp, loc_first (fun a γ => (a ^^^ γ) - γ) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨{0}, by simp, loc_first (fun a γ => ((a ^^^ γ) - γ) ^^^ a) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun _ b => xor_bij' b⟩
  · exact ⟨{0}, by simp, loc_first (fun a u => a ^^^ u) _ fun _ b => xor_bij' b⟩
  · exact ⟨{0}, by simp, loc_first (fun a u => (a ^^^ u) - u) _ fun _ b => xor_bij' b⟩
  · refine ⟨{0}, by simp, ?_⟩
    rw [show (goubinB2AFn : Ternary k) = fun a _ _ => a from
      funext fun a => funext fun b => funext fun γ => originalB2A_out hk a b γ]
    exact loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij

/-! ### Arithmetic to Boolean -/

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

private theorem omega_eq (a b γ t : BitVec k) :
    (γ &&& (γ ^^^ b)) ^^^ ((γ ^^^ (t ^^^ a)) &&& b) ^^^ (t &&& a) =
      γ ^^^ (t &&& (a ^^^ b)) ^^^ (a &&& b) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases γ[i] <;> cases t[i] <;> rfl

private def initialValues (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ, fun _ _ γ => γ <<< 1,
   fun _ b γ => γ ^^^ b, fun _ b γ => γ &&& (γ ^^^ b), fun a _ γ => (γ <<< 1) ^^^ a,
   fun a _ γ => γ ^^^ ((γ <<< 1) ^^^ a), fun a b γ => (γ ^^^ ((γ <<< 1) ^^^ a)) &&& b,
   fun a b γ => γ ^^^ (((γ <<< 1) ^^^ a) &&& b),
   fun a _ γ => (γ <<< 1) &&& a, omegaA2B]

private theorem initialA2B_values (a b γ : BitVec k) :
    Values (initialA2B k) (triple a b γ) ((initialValues k).map (fun f => f a b γ)) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b γ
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
  simp only [initialValues, List.map_cons, List.map_nil, omegaA2B, ← omega_eq, he]
  exact h

private theorem masked_bij (a _ : BitVec k) :
    Function.Bijective fun γ : BitVec k => γ ^^^ ((γ <<< 1) ^^^ a) := by
  apply triangular_bij
  intro x y i h
  simp only [BitVec.getLsbD_xor, h, Bool.xor_left_inj, imp_self]

private theorem initialA2B_loc (k : ℕ) : WireLoc (initialA2B k) := by
  refine wireLoc_of_list (initialValues k) initialA2B_values fun f hf => ?_
  simp only [initialValues, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0}, by simp, loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨{1}, by simp, loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (· <<< 1) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ fun _ b => xor_bij' b⟩
  · exact ⟨{1}, by simp, loc_second (fun b γ => γ &&& (γ ^^^ b)) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨{0}, by simp, loc_first (fun a γ => (γ <<< 1) ^^^ a) (fun _ _ γ => γ) id_bij⟩
  · exact ⟨∅, by simp, loc_none (fun u => u) _ masked_bij⟩
  · exact ⟨{1}, by simp, loc_second (fun b u => u &&& b) _ masked_bij⟩
  · refine ⟨∅, by simp, loc_none (fun u => u) _ fun a b => triangular_bij _ ?_⟩
    intro x y i h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, h, Bool.xor_left_inj, imp_self]
  · exact ⟨{0}, by simp, loc_first (fun a γ => (γ <<< 1) &&& a) (fun _ _ γ => γ) id_bij⟩
  · refine ⟨∅, by simp, loc_none (fun u => u) _ fun a b => triangular_bij _ ?_⟩
    intro x y i h
    simp only [omegaA2B, BitVec.getLsbD_xor, BitVec.getLsbD_and, h, Bool.xor_left_inj, imp_self]

private def tempA2B (n : ℕ) (a b γ : BitVec k) : BitVec k :=
  goubinU a b n ^^^ (γ <<< 1)

private def carryA2B (n : ℕ) (a b : BitVec k) : BitVec k :=
  match n with
  | 0 => 0
  | m + 1 => (goubinU a b m &&& (a ^^^ b)) ^^^ (a &&& b)

private theorem tempA2B_eq (n : ℕ) :
    (tempA2B n : Ternary k) = fun a b γ => (carryA2B n a b ^^^ γ) <<< 1 := by
  funext a b γ
  simp only [tempA2B, carryA2B, BitVec.shiftLeft_xor_distrib]
  cases n <;> simp [goubinU]

private theorem carry_bij (n : ℕ) (a b : BitVec k) :
    Function.Bijective fun γ : BitVec k => carryA2B n a b ^^^ γ := xor_bij _

private def halfStepA2B (n : ℕ) (a b γ : BitVec k) :=
  (tempA2B n a b γ &&& b) ^^^ omegaA2B a b γ

private def fullStepA2B (n : ℕ) (a b γ : BitVec k) :=
  halfStepA2B n a b γ ^^^ (tempA2B n a b γ &&& a)

private theorem halfStep_loc (n : ℕ) : Loc (k := k) ∅ (halfStepA2B n) := by
  refine loc_none (fun u => u) (halfStepA2B n) fun a b => triangular_bij _ ?_
  intro x y i h
  simp only [halfStepA2B, tempA2B, omegaA2B, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    h, Bool.xor_left_inj, Bool.xor_right_inj, imp_self]

private theorem fullStep_eq (n : ℕ) (a b γ : BitVec k) :
    fullStepA2B n a b γ = carryA2B (n + 1) a b ^^^ γ := by
  simp only [fullStepA2B, halfStepA2B, tempA2B, omegaA2B, carryA2B]
  generalize γ <<< 1 = t
  generalize goubinU a b n = u
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases γ[i] <;> cases t[i] <;> cases u[i] <;> rfl

private theorem fullStep_loc (n : ℕ) : Loc (k := k) ∅ (fullStepA2B n) := by
  refine loc_none (fun u => u) (fullStepA2B n) fun a b => ?_
  rw [show fullStepA2B n a b = fun γ => carryA2B (n + 1) a b ^^^ γ from
    funext (fullStep_eq n a b)]
  exact carry_bij _ a b

private theorem valAt_a (s : Word.State k 3) (a b γ : BitVec k) :
    valAt s (triple a b γ) 0 = a :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => γ) 0 0

private theorem valAt_b (s : Word.State k 3) (a b γ : BitVec k) :
    valAt s (triple a b γ) 1 = b :=
  Word.valAt_share s (fun _ : Fin 1 => ![a,b]) (fun _ : Fin 1 => γ) 0 1

private theorem loop_run (m n : ℕ) (s : Word.State k 3) (t : WireId) (hs : WireLoc s)
    (ht : t < 3 + s.size) (hw : 11 < 3 + s.size)
    (vt : ∀ a b γ, valAt s (triple a b γ) t = tempA2B n a b γ)
    (vw : ∀ a b γ, valAt s (triple a b γ) 11 = omegaA2B a b γ) :
    ∃ z u, goubinA2BLoopM 0 1 11 m t s = (z,u) ∧ Word.Step s u (5*m) 0 (2*m) ∧
      z < 3 + u.size ∧ WireLoc u ∧ ∀ a b γ, valAt u (triple a b γ) z = tempA2B (n + m) a b γ := by
  induction m generalizing n t s with
  | zero => exact ⟨t, s, rfl, Word.Step.refl _, ht, hs, vt⟩
  | succ m ih =>
    have hb : 1 < 3 + s.size := by omega
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s ht hb
    have a₁ (a b γ : BitVec k) :
        valAt s₁ (triple a b γ) (3 + s.size) = ((carryA2B n a b ^^^ γ) <<< 1) &&& b := by
      rw [v₁, vt, valAt_b, tempA2B_eq]
    have hs₁ := hs.step h₁ (S := {1}) (by simp)
      (loc_second (fun b u => (u <<< 1) &&& b) _ (carry_bij n)) a₁
    obtain ⟨s₂, e₂, h₂, v₂⟩ := Word.run_xor s₁ h₁.last (h₁.valid hw)
    have a₂ (a b γ : BitVec k) :
        valAt s₂ (triple a b γ) (3 + s₁.size) = halfStepA2B n a b γ := by
      rw [v₂, a₁, h₁.old _ _ hw, vw, halfStepA2B, tempA2B_eq]
    have hs₂ := hs₁.step h₂ (by simp) (halfStep_loc n) a₂
    have h₁₂ := h₁.trans h₂
    have ha : 0 < 3 + s₂.size := by omega
    obtain ⟨s₃, e₃, h₃, v₃⟩ := Word.run_and s₂ (h₁₂.valid ht) ha
    have a₃ (a b γ : BitVec k) :
        valAt s₃ (triple a b γ) (3 + s₂.size) = ((carryA2B n a b ^^^ γ) <<< 1) &&& a := by
      rw [v₃, h₁₂.old _ _ ht, vt, valAt_a, tempA2B_eq]
    have hs₃ := hs₂.step h₃ (S := {0}) (by simp)
      (loc_first (fun a u => (u <<< 1) &&& a) _ (carry_bij n)) a₃
    obtain ⟨s₄, e₄, h₄, v₄⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have a₄ (a b γ : BitVec k) :
        valAt s₄ (triple a b γ) (3 + s₃.size) = fullStepA2B n a b γ := by
      rw [v₄, h₃.old _ _ h₂.last, a₂, a₃, fullStepA2B, tempA2B_eq]
    have hs₄ := hs₃.step h₄ (by simp) (fullStep_loc n) a₄
    obtain ⟨s₅, e₅, h₅, v₅⟩ := Word.run_shl s₄ h₄.last 1
    have a₅ (a b γ : BitVec k) :
        valAt s₅ (triple a b γ) (3 + s₄.size) = (carryA2B (n + 1) a b ^^^ γ) <<< 1 := by
      rw [v₅, a₄, fullStep_eq]
    have hs₅ := hs₄.step h₅ (S := ∅) (by simp)
      (loc_none (· <<< 1) _ (carry_bij (n + 1))) a₅
    have h := ((h₁₂.trans h₃).trans h₄).trans h₅
    obtain ⟨z, u, eu, hu, hz, hsu, vu⟩ :=
      ih (n + 1) s₅ _ hs₅ h₅.last (h.valid hw)
        (fun a b γ => (a₅ a b γ).trans (by rw [tempA2B_eq]))
        (fun a b γ => (h.old _ _ hw).trans (vw a b γ))
    refine ⟨z, u, ?_, (h.trans hu).cast (by omega) rfl (by omega), hz, hsu, ?_⟩
    · simp only [goubinA2BLoopM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, eu]
    · rw [show n + (m+1) = n+1 + m by omega]
      exact vu

/-- The common part of the original program and of the variant. -/
private theorem prefix_run (k : ℕ)
    (cont : WireId → WireId → WireId → WireId → WireId →
      BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId))) :
    ((do
      let a := 0
      let r := 1
      let γ ← freshRand 2
      let t ← Word.shl γ 1
      let r' ← Word.xor γ r
      let ω ← Word.and γ r'
      let x ← Word.xor t a
      let y ← Word.xor γ x
      let g ← Word.and y r
      let ω ← Word.xor ω g
      let g ← Word.and t a
      let ω ← Word.xor ω g
      cont t r' x y ω) : BuildM (wordSignature k) (1 * 2 + 1) _).run' =
        cont 3 4 6 7 11 (initialA2B k) := by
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

private theorem original_split (k : ℕ) :
    (goubinA2BBody k).run' = ((do
      let t ← goubinA2BLoopM (k := k) 0 1 11 (k-1) 3
      let x ← Word.xor 6 t
      pure [[x, 1]]) : BuildM (wordSignature k) (1 * 2 + 1) _) (initialA2B k) := by
  exact prefix_run k (fun t _ x _ ω => do
    let t ← goubinA2BLoopM 0 1 ω (k-1) t
    let x ← Word.xor x t
    pure [[x, 1]])

private theorem variant_split (k : ℕ) :
    (goubinA2BOneRandBody k).run' = ((do
      let t ← goubinA2BLoopM (k := k) 0 1 11 (k-1) 3
      let x ← Word.xor 7 t
      pure [[x, 4]]) : BuildM (wordSignature k) (1 * 2 + 1) _) (initialA2B k) := by
  exact prefix_run k (fun t r' _ y ω => do
    let t ← goubinA2BLoopM 0 1 ω (k-1) t
    let x ← Word.xor y t
    pure [[x, r']])

/-- The state after the loop. -/
private theorem loop_state (k : ℕ) :
    ∃ t u, goubinA2BLoopM (k := k) 0 1 11 (k-1) 3 (initialA2B k) = (t, u) ∧
      Word.Step (initialA2B k) u (5*(k-1)) 0 (2*(k-1)) ∧ t < 3 + u.size ∧ WireLoc u ∧
      ∀ a b γ, valAt u (triple a b γ) t = tempA2B (k-1) a b γ := by
  let s := initialA2B k
  have sz : s.size = 9 := rfl
  have vt (a b γ : BitVec k) : valAt s (triple a b γ) 3 = tempA2B 0 a b γ := by
    simp only [tempA2B, goubinU]
    simp
    exact (initialA2B_values a b γ).get 3 (by simp [initialValues])
  have vw (a b γ : BitVec k) : valAt s (triple a b γ) 11 = omegaA2B a b γ :=
    (initialA2B_values a b γ).get 11 (by simp [initialValues])
  have h₃ : 3 < 3 + s.size := by omega
  have h₁₁ : 11 < 3 + s.size := by omega
  obtain ⟨t, u, eu, hu, ht, hs, vu⟩ := loop_run (k-1) 0 s 3 (initialA2B_loc k) h₃ h₁₁ vt vw
  exact ⟨t, u, eu, hu, ht, hs, by simpa only [Nat.zero_add] using vu⟩

private theorem final_eq (a b γ : BitVec k) :
    ((γ <<< 1) ^^^ a) ^^^ tempA2B (k-1) a b γ = (a + b) ^^^ b := by
  rw [add_eq_xor_goubinU a b (k-1) (by omega), tempA2B]
  have h : ((γ <<< 1) ^^^ a) ^^^ (goubinU a b (k-1) ^^^ (γ <<< 1)) =
      a ^^^ goubinU a b (k-1) ^^^ ((γ <<< 1) ^^^ (γ <<< 1)) := by ac_rfl
  have h' : a ^^^ b ^^^ goubinU a b (k-1) ^^^ b = a ^^^ goubinU a b (k-1) ^^^ (b ^^^ b) := by
    ac_rfl
  rw [h, h']
  simp

private theorem variantA2B_run (k : ℕ) :
    ∃ z u, (goubinA2BOneRandBody k).run' = ([[z,4]],u) ∧
      u.size = 10 + 5*(k-1) ∧ u.ok = true ∧ u.nextRand = 1 ∧ z < 3 + u.size ∧ WireLoc u ∧
      (∀ a b γ, valAt u (triple a b γ) z = γ ^^^ ((a + b) ^^^ b)) ∧
      ∀ a b γ, valAt u (triple a b γ) 4 = γ ^^^ b := by
  obtain ⟨t, u, eu, hu, ht, hs, vu⟩ := loop_state k
  have sz : (initialA2B k).size = 9 := rfl
  have hy : 7 < 3 + (initialA2B k).size := by omega
  have hr : 4 < 3 + (initialA2B k).size := by omega
  obtain ⟨v, ev, hv, vv⟩ := Word.run_xor u (hu.valid hy) ht
  have vy (a b γ : BitVec k) :
      valAt (initialA2B k) (triple a b γ) 7 = γ ^^^ ((γ <<< 1) ^^^ a) :=
    (initialA2B_values a b γ).get 7 (by simp [initialValues])
  have vr (a b γ : BitVec k) : valAt (initialA2B k) (triple a b γ) 4 = γ ^^^ b :=
    (initialA2B_values a b γ).get 4 (by simp [initialValues])
  have vz (a b γ : BitVec k) :
      valAt v (triple a b γ) (3 + u.size) = γ ^^^ ((a + b) ^^^ b) := by
    rw [vv, hu.old _ _ hy, vy, vu, BitVec.xor_assoc, final_eq]
  refine ⟨3 + u.size, v, ?_, ?_, ?_, ?_, hv.last,
    hs.step hv (S := ∅) (by simp) (loc_none (fun u => u) _ fun a b => xor_bij' _) vz, vz, ?_⟩
  · rw [variant_split]
    simp only [BuildM.bind_apply, eu, ev, BuildM.pure_apply]
  · rw [hv.size, hu.size, sz]
    omega
  · rw [hv.ok, hu.ok]
    rfl
  · rw [hv.rand, hu.rand]
    rfl
  · intro a b γ
    rw [hv.old _ _ (hu.valid hr), hu.old _ _ hr, vr]

private theorem originalA2B_run (hk : k ≤ 1) :
    ∃ z u, (goubinA2BBody k).run' = ([[z,1]],u) ∧ WireLoc u ∧
      ∀ a b γ, valAt u (triple a b γ) z = a := by
  obtain ⟨t, u, eu, hu, ht, hs, vu⟩ := loop_state k
  have sz : (initialA2B k).size = 9 := rfl
  have hx : 6 < 3 + (initialA2B k).size := by omega
  obtain ⟨v, ev, hv, vv⟩ := Word.run_xor u (hu.valid hx) ht
  have vx (a b γ : BitVec k) :
      valAt (initialA2B k) (triple a b γ) 6 = (γ <<< 1) ^^^ a :=
    (initialA2B_values a b γ).get 6 (by simp [initialValues])
  have vz (a b γ : BitVec k) : valAt v (triple a b γ) (3 + u.size) = a := by
    rw [vv, hu.old _ _ hx, vx, vu, final_eq, add_eq_xor hk]
    simp [BitVec.xor_assoc]
  refine ⟨3 + u.size, v, ?_, hs.step hv (S := {0}) (by simp)
    (loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij) vz, vz⟩
  rw [original_split]
  simp only [BuildM.bind_apply, eu, ev, BuildM.pure_apply]

end OneRand

open OneRand

/-! ### The word sizes for which the conversions of Goubin are PINI -/

/-- For an order `1 ≤ t`, Goubin's Boolean to arithmetic conversion is PINI if and only if the word size
is at most one. -/
theorem goubinB2A_isPINI_iff (k t : ℕ) (ht : 1 ≤ t) :
    IsPINI ((goubinB2A k).toGadget (wordInterp k)) t ↔ k ≤ 1 := by
  constructor
  · intro h
    by_contra hk
    exact goubinB2A_not_isPINI k t (by omega) ht h
  · intro hk
    refine IsPINI.each_order (pini (goubinB2ABody k) (i := 9) (j := 1) (run_pair _ rfl)
      (originalB2A_loc hk) ?_ ?_) t
    · have h : (fun a b γ => Word.valAt (goubinB2ABody k).run'.2 (triple a b γ) 9) =
          fun a _ _ => a := by
        funext a b γ
        exact ((originalB2A_values a b γ).get 9 (by simp [originalB2A])).trans
          (originalB2A_out hk a b γ)
      rw [h]
      exact loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij
    · have h : (fun a b γ => Word.valAt (goubinB2ABody k).run'.2 (triple a b γ) 1) =
          fun _ b _ => b := by
        funext a b γ
        exact (originalB2A_values a b γ).get 1 (by simp [originalB2A])
      rw [h]
      exact loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij

/-- For an order `1 ≤ t`, Goubin's arithmetic to Boolean conversion is PINI if and only if the word size
is at most one. -/
theorem goubinA2B_isPINI_iff (k t : ℕ) (ht : 1 ≤ t) :
    IsPINI ((goubinA2B k).toGadget (wordInterp k)) t ↔ k ≤ 1 := by
  constructor
  · intro h
    by_contra hk
    exact goubinA2B_not_isPINI k t (by omega) ht h
  · intro hk
    obtain ⟨z, u, e, hs, vz⟩ := originalA2B_run hk
    refine IsPINI.each_order (pini (goubinA2BBody k) e hs ?_ ?_) t
    · simp only [vz]
      exact loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij
    · simp only [valAt_b]
      exact loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij

/-- The exact condition for all orders and all word sizes, for the Boolean to arithmetic direction. -/
theorem goubinB2A_isPINI_iff_order (k t : ℕ) :
    IsPINI ((goubinB2A k).toGadget (wordInterp k)) t ↔ t = 0 ∨ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨fun _ => Or.inl rfl, fun _ => MixedPINI.isPINI_zero _⟩
  · rw [goubinB2A_isPINI_iff k t ht]
    exact ⟨Or.inr, fun h => h.resolve_left ht.ne'⟩

/-- The exact condition for all orders and all word sizes, for the arithmetic to Boolean direction. -/
theorem goubinA2B_isPINI_iff_order (k t : ℕ) :
    IsPINI ((goubinA2B k).toGadget (wordInterp k)) t ↔ t = 0 ∨ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨fun _ => Or.inl rfl, fun _ => MixedPINI.isPINI_zero _⟩
  · rw [goubinA2B_isPINI_iff k t ht]
    exact ⟨Or.inr, fun h => h.resolve_left ht.ne'⟩

private theorem card_one_word (k : ℕ) : Fintype.card (Fin 1 → BitVec k) = 2 ^ k := by
  rw [Fintype.card_fun, Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin,
    Fintype.card_fin, Nat.pow_one]

/-! ### The Boolean to arithmetic conversion with one random word -/

/-- The program obeys the conditions of the builder. -/
theorem goubinB2AOneRand_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2AOneRandBody k) = true := by
  rfl

/-- The cost is 7 gates for each word size. This is the cost of Goubin's conversion. -/
theorem goubinB2AOneRand_size (k : ℕ) : (goubinB2AOneRand k).size = 7 := by
  rfl

/-- The circuit has one random word. -/
theorem goubinB2AOneRand_randCount (k : ℕ) : (goubinB2AOneRand k).randCount = 1 := by
  rfl

/-- The values of the output shares. -/
theorem goubinB2AOneRand_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinB2AOneRand k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 ^^^ x 0 1) - (x 0 1 ^^^ γ 0), x 0 1 ^^^ γ 0] := by
  refine (output_eq (goubinB2AOneRandBody k) (i := 9) (j := 4) (run_pair _ rfl) x γ).trans ?_
  have h := variantB2A_values (x 0 0) (x 0 1) (γ 0)
  have h₉ := (h.get 9 (by simp [variantB2A])).trans (variantB2A_eq _ _ _)
  have h₄ := h.get 4 (by simp [variantB2A])
  exact congrArg₂ (fun u v => (![u, v] : Fin 2 → BitVec k)) h₉ h₄

/-- Correctness: the conversion keeps the secret. -/
theorem goubinB2AOneRand_implements (k : ℕ) :
    Implements ((goubinB2AOneRand k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x γ i
  rw [Subsingleton.elim i 0, goubinB2AOneRand_output k x γ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two]

/-- The conversion with one random word is 1-SNI for each word size. -/
theorem goubinB2AOneRand_isSNI (k : ℕ) :
    IsSNI ((goubinB2AOneRand k).toGadget (wordInterp k)) 1 := by
  refine sni (goubinB2AOneRandBody k) (i := 9) (j := 4) (run_pair _ rfl)
    (variantB2A_loc k) ?_ ?_
  · have h : (fun a b γ => Word.valAt (goubinB2AOneRandBody k).run'.2 (triple a b γ) 9) =
        fun a b γ => (a ^^^ b) - (b ^^^ γ) := by
      funext a b γ
      exact ((variantB2A_values a b γ).get 9 (by simp [variantB2A])).trans (variantB2A_eq a b γ)
    rw [h]
    exact loc_none (fun u => u) _ variantB2A_out_bij
  · have h : (fun a b γ => Word.valAt (goubinB2AOneRandBody k).run'.2 (triple a b γ) 4) =
        fun _ b γ => b ^^^ γ := by
      funext a b γ
      exact (variantB2A_values a b γ).get 4 (by simp [variantB2A])
    rw [h]
    exact loc_none (fun u => u) _ fun _ b => xor_bij b

/-- The conversion with one random word is PINI for each order and each word size. The security content is
1-SNI: for two shares, the simulator can request the two share indices for the orders two and above. -/
theorem goubinB2AOneRand_isPINI (k t : ℕ) :
    IsPINI ((goubinB2AOneRand k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (goubinB2AOneRand_isSNI k) t

/-- The conversion with one random word has the smallest random space. Each correct Boolean to arithmetic
conversion `G` with two shares that is 1-SNI, with a finite random space `R` that is uniform and not
empty, has at least as many random values. -/
theorem goubinB2AOneRand_card_le {k : ℕ} {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}
    (hG : Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s) (h : IsSNI G 1) :
    Fintype.card (Fin (goubinB2AOneRand k).randCount → BitVec k) ≤ Fintype.card R := by
  refine (card_one_word k).trans_le (Nat.le_of_dvd Fintype.card_pos ?_)
  simpa using MixedPINI.two_pow_dvd_card_of_isSNI_b2a hG h

/-! ### The arithmetic to Boolean conversion with one random word -/

/-- The program obeys the conditions of the builder. -/
theorem goubinA2BOneRand_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BOneRandBody k) = true := by
  obtain ⟨z, u, e, sz, ok, rand, hz, _⟩ := variantA2B_run k
  apply Word.buildOk_single e ok rand _ rfl
  intro a ha
  have ha : a = z ∨ a = 4 := by simpa using ha
  rcases ha with rfl | rfl
  · exact hz
  · change 4 < 3 + u.size
    omega

/-- For `1 ≤ k` the cost is `5 * k + 5` gates. This is the cost of Goubin's conversion. For `k = 0` the
two programs have 10 gates. -/
theorem goubinA2BOneRand_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2BOneRand k).size = 5 * k + 5 := by
  obtain ⟨z, u, e, h, _⟩ := variantA2B_run k
  change (goubinA2BOneRandBody k).run'.2.size = _
  rw [e]
  change u.size = _
  omega

/-- The circuit has one random word. -/
theorem goubinA2BOneRand_randCount (k : ℕ) : (goubinA2BOneRand k).randCount = 1 := by
  rfl

/-- The values of the output shares. -/
theorem goubinA2BOneRand_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinA2BOneRand k).toGadget (wordInterp k)).output x γ 0 =
      ![γ 0 ^^^ ((x 0 0 + x 0 1) ^^^ x 0 1), γ 0 ^^^ x 0 1] := by
  obtain ⟨z, u, e, _, _, _, _, _, vz, vr⟩ := variantA2B_run k
  refine (output_eq (goubinA2BOneRandBody k) e x γ).trans ?_
  rw [vz, vr]

/-- Correctness: the conversion keeps the secret. -/
theorem goubinA2BOneRand_implements (k : ℕ) :
    Implements ((goubinA2BOneRand k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro x γ i
  rw [Subsingleton.elim i 0, goubinA2BOneRand_output k x γ]
  simp only [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h (g s b : BitVec k) : g ^^^ (s ^^^ b) ^^^ (g ^^^ b) = s ^^^ (g ^^^ g) ^^^ (b ^^^ b) := by
    ac_rfl
  rw [h]
  simp

/-- The conversion with one random word is 1-SNI for each word size. -/
theorem goubinA2BOneRand_isSNI (k : ℕ) :
    IsSNI ((goubinA2BOneRand k).toGadget (wordInterp k)) 1 := by
  obtain ⟨z, u, e, _, _, _, _, hs, vz, vr⟩ := variantA2B_run k
  refine sni (goubinA2BOneRandBody k) e hs ?_ ?_
  · simp only [vz]
    exact loc_none (fun u => u) _ fun a b => xor_bij' _
  · simp only [vr]
    exact loc_none (fun u => u) _ fun _ b => xor_bij' b

/-- The conversion with one random word is PINI for each order and each word size. The security content is
1-SNI: for two shares, the simulator can request the two share indices for the orders two and above. -/
theorem goubinA2BOneRand_isPINI (k t : ℕ) :
    IsPINI ((goubinA2BOneRand k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (goubinA2BOneRand_isSNI k) t

/-- The conversion with one random word has the smallest random space. Each correct arithmetic to Boolean
conversion `G` with two shares that is 1-SNI, with a finite random space `R` that is uniform and not
empty, has at least as many random values. -/
theorem goubinA2BOneRand_card_le {k : ℕ} {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}
    (hG : Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s) (h : IsSNI G 1) :
    Fintype.card (Fin (goubinA2BOneRand k).randCount → BitVec k) ≤ Fintype.card R := by
  refine (card_one_word k).trans_le (Nat.le_of_dvd Fintype.card_pos ?_)
  simpa using MixedPINI.two_pow_dvd_card_of_isSNI_a2b hG h

/-! ### A separate refresh before the conversion -/

namespace OneRand

/-- A refresh of two shares with one uniform word gives a uniform sharing, if the first output
share is a permutation of the word. -/
private theorem uniform_two {W : Type*} {encI enc : Encoding 2 (BitVec k)}
    (hdet : ∀ y y' : Fin 2 → BitVec k, enc.decode y = enc.decode y' → y 0 = y' 0 → y = y')
    {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → BitVec k) W}
    (hG : Implements G encI enc fun s => s) (x : Fin 1 → Fin 2 → BitVec k)
    (f : BitVec k → BitVec k) (hf : Function.Bijective f)
    (hout : ∀ ρ, G.output x ρ 0 0 = f (ρ 0)) :
    ∃ s : Fin 1 → BitVec k, SameDist (G.output x)
      fun (y : (i : Fin 1) → enc.Sharing (s i)) i => (y i).1 := by
  let s (i : Fin 1) := encI.decode (x i)
  let e (ρ : Fin 1 → BitVec k) (i : Fin 1) : enc.Sharing (s i) := ⟨G.output x ρ i, hG x ρ i⟩
  have he : Function.Bijective e := by
    constructor
    · intro ρ ρ' h
      have h := congrArg (fun y : (i : Fin 1) → enc.Sharing (s i) => (y 0).1 0) h
      have h := hf.injective ((hout ρ).symm.trans (h.trans (hout ρ')))
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · intro y
      obtain ⟨r, hr⟩ := hf.surjective ((y 0).1 0)
      refine ⟨fun _ => r, funext fun i => Subtype.ext ?_⟩
      rw [Subsingleton.elim i 0]
      exact hdet _ _ ((hG x (fun _ => r) 0).trans (y 0).2.symm) ((hout _).trans hr)
  exact ⟨s, sameDist_of_equiv (Equiv.ofBijective e he) fun _ => rfl⟩

private theorem refreshMasks_two_out (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((refreshMasks 2 k).toGadget (wordInterp k)).output x ρ 0 0 = x 0 0 ^^^ ρ 0 := by
  have h := start_values (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2 rfl
    (x 0 0) (x 0 1) (ρ 0)
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .xor [1, 2] rfl (by simp)
  have e := congrFun (output_eq (refreshMasksBody 2 k) (i := 3) (j := 4) (run_pair _ rfl) x ρ) 0
  exact e.trans (h.get 3 (by simp))

private def refreshValues (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ γ => γ, fun a _ γ => a + γ, fun _ b γ => b - γ]

private theorem refresh_values (a b γ : BitVec k) :
    Values (addRefreshTwoBody k).run'.2 (triple a b γ)
      ((refreshValues k).map fun f => f a b γ) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b γ
  have h := h.gate .add [0, 2] rfl (by simp)
  exact h.gate .sub [1, 2] rfl (by simp)

end OneRand

/-- The program obeys the conditions of the builder. -/
theorem addRefreshTwo_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (addRefreshTwoBody k) = true := by
  rfl

/-- The values of the output shares of the arithmetic refresh. -/
theorem addRefreshTwo_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((addRefreshTwo k).toGadget (wordInterp k)).output x ρ 0 =
      ![x 0 0 + ρ 0, x 0 1 - ρ 0] := by
  refine (output_eq (addRefreshTwoBody k) (i := 3) (j := 4) (run_pair _ rfl) x ρ).trans ?_
  have h := refresh_values (x 0 0) (x 0 1) (ρ 0)
  exact congrArg₂ (fun u v => (![u, v] : Fin 2 → BitVec k))
    (h.get 3 (by simp [refreshValues])) (h.get 4 (by simp [refreshValues]))

/-- Correctness: the arithmetic refresh keeps the secret. -/
theorem addRefreshTwo_implements (k : ℕ) :
    Implements ((addRefreshTwo k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, addRefreshTwo_output k x ρ]
  simp only [addEncoding, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

/-- The arithmetic refresh of two shares is 1-SNI. -/
theorem addRefreshTwo_isSNI (k : ℕ) :
    IsSNI ((addRefreshTwo k).toGadget (wordInterp k)) 1 := by
  have get (i : ℕ) (hi : i < (refreshValues k).length) :
      (fun a b γ => Word.valAt (addRefreshTwoBody k).run'.2 (triple a b γ) i) =
        (refreshValues k)[i] := by
    funext a b γ
    rw [(refresh_values a b γ).get i (by simpa using hi), List.getElem_map]
  refine sni (addRefreshTwoBody k) (i := 3) (j := 4) (run_pair _ rfl)
    (wireLoc_of_list (refreshValues k) refresh_values fun f hf => ?_) ?_ ?_
  · simp only [refreshValues, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0}, by simp, loc_first (fun a _ => a) (fun _ _ γ => γ) id_bij⟩
    · exact ⟨{1}, by simp, loc_second (fun b _ => b) (fun _ _ γ => γ) id_bij⟩
    · exact ⟨∅, by simp, loc_none (fun u => u) (fun _ _ γ => γ) id_bij⟩
    · exact ⟨∅, by simp, loc_none (fun u => u) _ fun a _ => add_bij a⟩
    · exact ⟨∅, by simp, loc_none (fun u => u) _ fun _ b => sub_bij b⟩
  · rw [get 3 (by simp [refreshValues])]
    exact loc_none (fun u => u) _ fun a _ => add_bij a
  · rw [get 4 (by simp [refreshValues])]
    exact loc_none (fun u => u) _ fun _ b => sub_bij b

/-- The library refresh of the two Boolean shares before Goubin's conversion gives a gadget that is
1-SNI. -/
theorem goubinB2A_comp_refresh_isSNI (k : ℕ) :
    IsSNI (((goubinB2A k).toGadget (wordInterp k)).comp
      ((refreshMasks 2 k).toGadget (wordInterp k))) 1 := by
  refine (goubinB2A_isProbingSecure k).isSNI_one_of_uniform_refresh (refreshMasks_isNI 2 k 1)
    (xorEncoding_isSurjective 1 k) fun x => ?_
  refine uniform_two (fun y y' h h₀ => ?_) (refreshMasks_implements 2 k) x (x 0 0 ^^^ ·)
    (xor_bij _) (refreshMasks_two_out x)
  simp only [xorEncoding, xorSum_two, h₀, BitVec.xor_right_inj] at h
  funext j
  fin_cases j
  · exact h₀
  · exact h

/-- An arithmetic refresh of the two shares before Goubin's conversion gives a gadget that is
1-SNI. -/
theorem goubinA2B_comp_refresh_isSNI (k : ℕ) :
    IsSNI (((goubinA2B k).toGadget (wordInterp k)).comp
      ((addRefreshTwo k).toGadget (wordInterp k))) 1 := by
  refine (goubinA2B_isProbingSecure k).isSNI_one_of_uniform_refresh (addRefreshTwo_isSNI k).isNI
    (addEncoding_isSurjective 1 (BitVec k)) fun x => ?_
  refine uniform_two (fun y y' h h₀ => ?_) (addRefreshTwo_implements k) x (x 0 0 + ·)
    (add_bij _) fun ρ => congrFun (addRefreshTwo_output k x ρ) 0
  simp only [addEncoding, Fin.sum_univ_two, h₀] at h
  funext j
  fin_cases j
  · exact h₀
  · exact add_left_cancel h

end Masking
