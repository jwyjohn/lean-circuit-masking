/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Conversions
public import Masking.Circuit.Execution

/-!
# Tools for two-share word circuits with one random word

A circuit of the builder with two input shares `a`, `b` and one random word `r` has wires that are
functions `f a b r`. This file gives the tools to prove first-order PINI for such a circuit wire by
wire.

The file `Masking/Security/MixedPINI/OneRand.lean` has tools of the same kind, but they are
private. The tools here are public, and they have two additions: a criterion against 1-SNI, and
lemmas for words that split into the lowest bit and the other bits.

## Main definitions

* `Masking.PINIConv.Loc S f`: for a uniform word `r`, the distribution of `f a b r` depends only
  on the shares in `S`.
* `Masking.PINIConv.Values s x vs`: the list `vs` has the values of all wires of the state `s`.

## Main statements

* `isPINI_one_of_loc`: 1-PINI from `Loc` for each wire and for the two outputs.
* `not_isSNI_one_of_out`: an output share whose values for two inputs are disjoint sets excludes
  1-SNI.
* `low_cases`, `bit_xor_shl`, `shl_one_eq_two_mul`: the lowest bit and the other bits of a word.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits
open Word (valAt inputs)

variable {k : ℕ}

/-! ### The lowest bit and the other bits -/

/-- A left shift by one position is the product with two. -/
theorem shl_one_eq_two_mul (y : BitVec k) : y <<< 1 = 2 * y := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-- The word with the lowest bit of `x` and zero in the other bits, as a circuit computes it
with three gates. -/
def low (x : BitVec k) : BitVec k := x ^^^ ((x >>> 1) <<< 1)

/-- A word cancels in an XOR. -/
theorem xor_cancel_left (g x : BitVec k) : g ^^^ (g ^^^ x) = x := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Exchange the first two words of an XOR of three words. -/
theorem xor_left_comm (a b c : BitVec k) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

/-- A word is the XOR of its lowest bit and its other bits. -/
theorem low_xor (x : BitVec k) : low x ^^^ ((x >>> 1) <<< 1) = x := by
  rw [low, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The word `low x` is `0` or `1`. -/
theorem low_cases (x : BitVec k) : low x = 0 ∨ low x = 1 := by
  unfold low
  by_cases h : x.getLsbD 0
  · right
    ext i hi
    by_cases h0 : i = 0
    · subst h0
      simp [h]
    · have : 1 ≤ i := by omega
      simp [BitVec.getElem_one, h0, hi, this]
  · left
    ext i hi
    by_cases h0 : i = 0
    · subst h0
      simp only [BitVec.getLsbD_eq_getElem hi] at h
      simp [h]
    · have : 1 ≤ i := by omega
      simp [h0, hi, this]

/-- A word that is `0` or `1` and an even word have no common bit. Their XOR is their sum. -/
theorem bit_xor_shl {e : BitVec k} (he : e = 0 ∨ e = 1) (y : BitVec k) :
    e ^^^ (y <<< 1) = e + (y <<< 1) := by
  rcases he with rfl | rfl
  · simp
  · rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi
      by_cases h0 : i = 0 <;> simp [BitVec.getElem_one, h0]
    · ext i hi
      by_cases h0 : i = 0 <;> simp [BitVec.getElem_one, h0]

/-! ### Wires as functions of two shares and one random word -/

/-- A function of the two input shares and the random word. -/
abbrev Ternary (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k

/-- The program inputs for the shares `a`, `b` and the random word `γ`. -/
abbrev triple (a b γ : BitVec k) : Fin 3 → BitVec k :=
  inputs (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ)

/-- For a uniform word `γ`, the distribution of `f a b γ` depends only on the shares in `S`. -/
def Loc (S : Finset (Fin 2)) (f : Ternary k) : Prop :=
  ∀ a b a' b', (0 ∈ S → a = a') → (1 ∈ S → b = b') → SameDist (f a b) (f a' b')

/-- A function of the first share and the random word depends on the first share only. -/
theorem loc_fst (g : BitVec k → BitVec k → BitVec k) : Loc {0} fun a _ γ => g a γ := by
  intro a b a' b' h _
  obtain rfl := h (by simp)
  exact sameDist_of_equiv (Equiv.refl _) fun _ => rfl

/-- A function of the second share and the random word depends on the second share only. -/
theorem loc_snd (g : BitVec k → BitVec k → BitVec k) : Loc {1} fun _ b γ => g b γ := by
  intro a b a' b' _ h
  obtain rfl := h (by simp)
  exact sameDist_of_equiv (Equiv.refl _) fun _ => rfl

/-- Two permutations of the random word give the same distribution. -/
theorem sameDist_of_bijective {p q : BitVec k → BitVec k} (hp : Function.Bijective p)
    (hq : Function.Bijective q) (g : BitVec k → BitVec k) :
    SameDist (fun γ => g (p γ)) (fun γ => g (q γ)) :=
  ((isUniform_of_bijective hp).sameDist (isUniform_of_bijective hq)).comp g

/-- A function of a permutation of the random word depends on no share. -/
theorem loc_none (g : BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc ∅ fun a b γ => g (p a b γ) :=
  fun a b a' b' _ _ => sameDist_of_bijective (hp a b) (hp a' b') g

/-- A function of the first share and of a permutation of the random word depends on the first
share only. -/
theorem loc_first (g : BitVec k → BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc {0} fun a b γ => g a (p a b γ) := by
  intro a b a' b' h _
  obtain rfl := h (by simp)
  exact sameDist_of_bijective (hp a b) (hp a b') (g a)

/-- A function of the second share and of a permutation of the random word depends on the second
share only. -/
theorem loc_second (g : BitVec k → BitVec k → BitVec k) (p : Ternary k)
    (hp : ∀ a b, Function.Bijective (p a b)) : Loc {1} fun a b γ => g b (p a b γ) := by
  intro a b a' b' _ h
  obtain rfl := h (by simp)
  exact sameDist_of_bijective (hp a b) (hp a' b) (g b)

/-- The XOR with a fixed word on the left is a permutation. -/
theorem xor_left_bijective (a : BitVec k) : Function.Bijective (a ^^^ ·) :=
  Function.Involutive.bijective (by intro b; simp [← BitVec.xor_assoc])

/-- The XOR with a fixed word on the right is a permutation. -/
theorem xor_right_bijective (a : BitVec k) : Function.Bijective (· ^^^ a) :=
  Function.Involutive.bijective (by intro b; simp [BitVec.xor_assoc])

/-- The difference from a fixed word is a permutation. -/
theorem sub_left_bijective (a : BitVec k) : Function.Bijective (a - ·) :=
  Function.Involutive.bijective (by intro b; simp)

/-- The subtraction of a fixed word is a permutation. -/
theorem sub_right_bijective (a : BitVec k) : Function.Bijective (· - a) :=
  ⟨fun x y h => by simpa using congrArg (· + a) h, fun y => ⟨y + a, by simp⟩⟩

/-- The addition of a fixed word is a permutation. -/
theorem add_right_bijective (a : BitVec k) : Function.Bijective (· + a) :=
  ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - a, by simp⟩⟩

/-! ### The values of the wires -/

/-- The list `vs` has the values of all wires of the state `s` for the inputs `x`, in the
sequence of the wire identifiers. -/
structure Values {n : ℕ} (s : Word.State k n) (x : Fin n → BitVec k)
    (vs : List (BitVec k)) : Prop where
  /-- The list has one entry per wire. -/
  len : vs.length = n + s.size
  /-- Each entry is the value of its wire. -/
  get : ∀ i (hi : i < vs.length), valAt s x i = vs[i]

/-- A new gate appends the value of its operation to the list. -/
theorem Values.gate {n : ℕ} {s : Word.State k n} {x : Fin n → BitVec k}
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

/-- A new gate appends the specified value `v` to the list, if `v` is the value of the operation.
With this form the list stays a list of short terms, also for a long program. -/
theorem Values.gate' {n : ℕ} {s : Word.State k n} {x : Fin n → BitVec k}
    {vs : List (BitVec k)} (h : Values s x vs) (o : WordOp k) (args : List WireId)
    (ha : args.length = (wordSignature k).Arity o)
    (hb : ∀ i ∈ args, i < vs.length) (v : BitVec k)
    (hv : wordInterp k o (fun i => vs[args.getD i.val 0]?.getD 0) = v) :
    Values (emitL o args s).2 x (vs ++ [v]) :=
  hv ▸ h.gate o args ha hb

/-- One step of the builder, if the number of gates of the state is known. The new gate has the
identifier `N + n`, and the new state has `n + 1` gates. A long program takes one such step for
each gate; this avoids a repeated computation of the sizes. -/
theorem emitL_run {N : ℕ} (s : Word.State k N) (o : WordOp k) (args : List WireId) (n : ℕ)
    (hs : s.size = n) (ha : args.length = (wordSignature k).Arity o)
    (hv : ∀ a ∈ args, a < N + n) :
    emitL o args s = (N + n, (emitL o args s).2) ∧ (emitL o args s).2.size = n + 1 := by
  obtain ⟨t, et, ht, _⟩ := Word.run_emitL s o args ha (fun a h => hs ▸ hv a h)
  rw [et]
  exact ⟨by rw [hs], by rw [ht.size, hs]⟩

/-- The initial values: the two shares and the random word. -/
theorem start_values (s : Word.State k 3) (hs : s.size = 0) (a b γ : BitVec k) :
    Values s (triple a b γ) [a, b, γ] := by
  refine ⟨by simp [hs], fun i hi => ?_⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl | rfl
  · exact Word.valAt_share s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0 0
  · exact Word.valAt_share s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0 1
  · exact Word.valAt_rand s (fun _ : Fin 1 => ![a, b]) (fun _ : Fin 1 => γ) 0

/-- The inputs of a gadget with one sharing of two shares and one random word. -/
theorem inputs_eq_triple (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    inputs x ρ = triple (x 0 0) (x 0 1) (ρ 0) := by
  have hx : x = fun _ => ![x 0 0, x 0 1] := by
    funext i j
    rw [Subsingleton.elim i 0]
    fin_cases j <;> rfl
  have hρ : ρ = fun _ => ρ 0 := by funext i; rw [Subsingleton.elim i 0]
  exact congrArg₂ inputs hx hρ

/-- The distribution of each wire depends on at most one share. -/
def WireLoc (s : Word.State k 3) : Prop :=
  ∀ i, i < 3 + s.size → ∃ S : Finset (Fin 2), S.card ≤ 1 ∧
    Loc S fun a b γ => valAt s (triple a b γ) i

/-- If a list of functions gives the values of all wires, and each function depends on at most
one share, then each wire depends on at most one share. -/
theorem wireLoc_of_list {s : Word.State k 3} (fs : List (Ternary k))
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

/-- The function of the wire `i`, read from the list of all wire functions. -/
theorem valAt_eq_of_list {s : Word.State k 3} (fs : List (Ternary k))
    (h : ∀ a b γ, Values s (triple a b γ) (fs.map fun f => f a b γ)) (i : ℕ)
    (hi : i < fs.length) : (fun a b γ => valAt s (triple a b γ) i) = fs[i] := by
  funext a b γ
  rw [(h a b γ).get i (by simpa using hi), List.getElem_map]

/-! ### The transfer to the gadget -/

/-- A wire function that depends on the shares in `S` is simulatable from `S`. -/
theorem Loc.simulatable {S : Finset (Fin 2)} {f : Ternary k} (h : Loc S f) :
    Simulatable (fun (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) =>
      f (x 0 0) (x 0 1) (ρ 0)) fun _ => S := by
  intro x x' hx
  obtain ⟨e, he⟩ := (h _ _ _ _ (fun h => hx 0 0 h) (fun h => hx 0 1 h)).exists_equiv
  let d := Equiv.funUnique (Fin 1) (BitVec k)
  exact sameDist_of_equiv (d.trans (e.trans d.symm)) fun ρ => he (ρ 0)

section Transfer

variable (body : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)))
  {t : Word.State k 3} {i j : ℕ}

/-- The output shares of a circuit of the builder, from the identifiers of the output wires. -/
theorem output_eq_valAt (e : body.run' = ([[i, j]], t)) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)).output x ρ 0 =
      ![valAt t (triple (x 0 0) (x 0 1) (ρ 0)) i, valAt t (triple (x 0 0) (x 0 1) (ρ 0)) j] := by
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans ?_
  rw [inputs_eq_triple]
  rfl

/-- The run of a program, if the identifiers of the output wires are known. -/
theorem run_pair (h : body.run'.1 = [[i, j]]) : body.run' = ([[i, j]], body.run'.2) :=
  Prod.ext h rfl

/-- Each probe of the gadget is simulatable from at most one share. -/
theorem wires_simulatable (h : WireLoc body.run'.2) (w : Option (Wire 3 body.run'.2.size)) :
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
      rw [resolve_toId, inputs_eq_triple] at h
      exact h.symm
    exact Eq.mp (congrArg (fun f => Simulatable f fun _ => S)
      (funext fun x => funext fun ρ => he x ρ)) hs.simulatable

/-- The wire of an output share as a function of the inputs. -/
theorem out_wire_eq (e : body.run' = ([[i, j]], t)) (l : Fin 2) :
    let G := (MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)
    G.wire (G.out 0 l) = fun x (ρ : Fin 1 → BitVec k) =>
      (![valAt t (triple (x 0 0) (x 0 1) (ρ 0)) i,
        valAt t (triple (x 0 0) (x 0 1) (ρ 0)) j] : Fin 2 → BitVec k) l :=
  funext fun x => funext fun ρ => congrFun (output_eq_valAt body e x ρ) l

/-- The two output shares are simulatable from the share sets of their wire functions. -/
theorem out_simulatable (e : body.run' = ([[i, j]], t)) {S T : Finset (Fin 2)}
    (hi : Loc S fun a b γ => valAt t (triple a b γ) i)
    (hj : Loc T fun a b γ => valAt t (triple a b γ) j) (l : Fin 2) :
    let G := (MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)
    Simulatable (G.wire (G.out 0 l)) fun _ => if l = 0 then S else T := by
  intro G
  rw [out_wire_eq body e l]
  fin_cases l
  · exact hi.simulatable
  · exact hj.simulatable

/-- **First-order PINI, wire by wire.** Each wire depends on at most one share, the first output
share depends on the first input share only, and the second output share depends on the second
input share only. -/
theorem isPINI_one_of_loc (e : body.run' = ([[i, j]], t)) (h : WireLoc t)
    (hi : Loc {0} fun a b γ => valAt t (triple a b γ) i)
    (hj : Loc {1} fun a b γ => valAt t (triple a b γ) j) :
    IsPINI ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) 1 := by
  obtain rfl : body.run'.2 = t := congrArg Prod.snd e
  refine isPINI_one_of_wire _ (fun w => wires_simulatable body h w) fun l => ?_
  have hs := out_simulatable body e hi hj l
  fin_cases l <;> exact hs

/-- **A criterion against first-order SNI.** If the second output share takes disjoint sets of
values for two inputs, then the gadget is not 1-SNI. -/
theorem not_isSNI_one_of_out (e : body.run' = ([[i, j]], t)) (a b a' b' : BitVec k)
    (hne : ∀ γ γ', valAt t (triple a b γ) j ≠ valAt t (triple a' b' γ') j) :
    ¬ IsSNI ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) 1 := by
  intro h
  have hs := ((isSNI_one_iff_wire _).mp h).2 0 1
  rw [out_wire_eq body e 1] at hs
  obtain ⟨d, hd⟩ := (hs (fun _ => ![a, b]) (fun _ => ![a', b'])
    (fun _ _ hm => absurd hm (Finset.notMem_empty _))).exists_equiv
  exact hne 0 ((d fun _ => 0) (0 : Fin 1)) (hd fun _ => 0).symm

end Transfer

end Masking.PINIConv
