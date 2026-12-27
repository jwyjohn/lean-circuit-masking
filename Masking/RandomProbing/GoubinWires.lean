/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.Gadgets
import Masking.Circuit.Execution

/-!
# The wires of Goubin's Boolean to arithmetic conversion

The circuit `goubinB2A k` has ten wires. This file gives the value of each wire for each word
size `k`. It also gives the failure sets of the circuit as sets of wire numbers. The file
`Masking.RandomProbing.GoubinExact` uses these results for the exact failure function.

## The wires

The input shares are `a` and `b` with the secret `s = a ⊕ b`, and `γ` is the random value.
The wire `i` has the value `Masking.GoubinExact.val a b γ i`:

| Wire | Value | Wire | Value |
| --- | --- | --- | --- |
| 0 | `a` | 5 | `Φ(a, γ) ⊕ a` |
| 1 | `b` (output share) | 6 | `γ ⊕ b` |
| 2 | `γ` | 7 | `a ⊕ (γ ⊕ b)` |
| 3 | `a ⊕ γ` | 8 | `Φ(a, γ ⊕ b)` |
| 4 | `Φ(a, γ)` | 9 | `s - b` (output share) |

## Main statements

* `Masking.GoubinExact.wire_eq`: the wire `i` of the circuit has the value `val a b γ i`.
* `Masking.GoubinExact.map_wire`: the ten wires are all wires of the program.
* `Masking.GoubinExact.isFailureSet_map`: a set of wires is a failure set of the circuit exactly
  if the distribution of its values in the table depends on the secret.
-/

@[expose] public section

namespace Masking

open Finset Cslib.Circuits

variable {k : ℕ}

namespace GoubinExact

/-! ### The values of the wires -/

/-- The values of the ten wires for the input shares `a`, `b` and the random value `γ`. -/
def val (a b γ : BitVec k) : Fin 10 → BitVec k :=
  ![a, b, γ, a ^^^ γ, goubinPhi a γ, goubinPhi a γ ^^^ a, γ ^^^ b, a ^^^ (γ ^^^ b),
    goubinPhi a (γ ^^^ b), goubinPhi a (γ ^^^ b) ^^^ (goubinPhi a γ ^^^ a)]

open Word (valAt inputs)

/-- The list `vs` has the values of all wires of a builder state. -/
private structure Values {n : ℕ} (s : Word.State k n) (x : Fin n → BitVec k)
    (vs : List (BitVec k)) : Prop where
  len : vs.length = n + s.size
  get : ∀ i (hi : i < vs.length), valAt s x i = vs[i]

private theorem Values.gate {n : ℕ} {s : Word.State k n} {x : Fin n → BitVec k}
    {vs : List (BitVec k)} (h : Values s x vs) (o : WordOp k) (args : List WireId)
    (ha : args.length = (wordSignature k).Arity o) (hb : ∀ i ∈ args, i < vs.length) :
    Values (emitL o args s).2 x
      (vs ++ [wordInterp k o (fun i => vs[args.getD i.val 0]?.getD 0)]) := by
  obtain ⟨t, et, ht, vt⟩ := Word.run_emitL s o args ha (fun i hi => h.len ▸ hb i hi)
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

private theorem values (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    Values (goubinB2ABody k).run'.2 (inputs x ρ) (List.ofFn (val (x 0 0) (x 0 1) (ρ 0))) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h : Values s (inputs x ρ) [x 0 0, x 0 1, ρ 0] := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi' with rfl | rfl | rfl
    · exact Word.valAt_share s x ρ 0 0
    · exact Word.valAt_share s x ρ 0 1
    · exact Word.valAt_rand s x ρ 0
  have h := h.gate .xor [0, 2] rfl (by simp)
  have h := h.gate .sub [3, 2] rfl (by simp)
  have h := h.gate .xor [4, 0] rfl (by simp)
  have h := h.gate .xor [2, 1] rfl (by simp)
  have h := h.gate .xor [0, 6] rfl (by simp)
  have h := h.gate .sub [7, 6] rfl (by simp)
  exact h.gate .xor [8, 5] rfl (by simp)

/-- The wire with the number `i`. -/
def wire (k : ℕ) : Fin 10 ↪ Option (Wire (goubinB2A k).inputCount (goubinB2A k).size) where
  toFun i := resolve (goubinB2A k).inputCount (goubinB2A k).size i.val
  inj' i j h := by
    have hs (i : Fin 10) : (resolve (goubinB2A k).inputCount (goubinB2A k).size i.val).isSome :=
      (resolve_isSome_iff _ _ _).mpr i.isLt
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs i)
    have hw' := hw
    dsimp only at h
    rw [h] at hw'
    exact Fin.ext ((toId_of_resolve hw).symm.trans (toId_of_resolve hw'))

/-- The value of a wire of the circuit. -/
theorem wire_eq (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) (i : Fin 10) :
    ((goubinB2A k).toGadget (wordInterp k)).wire (wire k i) x ρ =
      val (x 0 0) (x 0 1) (ρ 0) i := by
  refine (Word.wire_val (o := 2) (goubinB2ABody k) x ρ i.val).trans ?_
  rw [(values x ρ).get i.val (by simp), List.getElem_ofFn]

/-- The ten wires are all wires of the program. -/
theorem map_wire (k : ℕ) : (univ : Finset (Fin 10)).map (wire k) = (goubinB2A k).wires := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      ((resolve_isSome_iff (goubinB2A k).inputCount (goubinB2A k).size i.val).mpr i.isLt)
    rw [show wire k i = some w from hw]
    exact (goubinB2A k).mem_wires w
  · rw [goubinB2A_card_wires, card_map, card_univ, Fintype.card_fin]

/-! ### Failure sets as sets of wire numbers -/

/-- The values on the wires `P` for the secret `s`. The sample is the pair of the share `b` and
of the random value `γ`. -/
def obs (P : Finset (Fin 10)) (s : BitVec k) (q : BitVec k × BitVec k) : P → BitVec k :=
  fun i => val (s ^^^ q.1) q.1 q.2 i.1

/-- The distribution of the values on the wires `P` depends on the secret. -/
def Fails (k : ℕ) (P : Finset (Fin 10)) : Prop :=
  ∃ s s' : BitVec k, ¬ SameDist (obs P s) (obs P s')

/-- A superset of a failure set is a failure set. -/
theorem Fails.mono {P Q : Finset (Fin 10)} (h : Fails k P) (hPQ : P ⊆ Q) : Fails k Q := by
  obtain ⟨s, s', h⟩ := h
  exact ⟨s, s', fun hQ => h (hQ.comp (Finset.restrict₂ (π := fun _ => BitVec k) hPQ))⟩

/-- Two pairs of random variables have the same relation `SameDist` if each pair is a function of
the other pair. -/
private theorem sameDist_iff_of_comp {A B B' α β : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Fintype B'] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : A ≃ B)
    (e' : A ≃ B') {f : B → α} {f' : B' → α} {g g' : A → β} (u : β → α) (v : α → β)
    (hf : f ∘ e = u ∘ g) (hf' : f' ∘ e' = u ∘ g') (hg : v ∘ (f ∘ e) = g)
    (hg' : v ∘ (f' ∘ e') = g') :
    SameDist f f' ↔ SameDist g g' := by
  have : Nonempty B := e.nonempty_congr.mp inferInstance
  have : Nonempty B' := e'.nonempty_congr.mp inferInstance
  constructor
  · intro h
    have h := (((sameDist_comp_equiv e f).trans h).trans (sameDist_comp_equiv e' f').symm).comp v
    rwa [hg, hg'] at h
  · intro h
    have h := h.comp u
    rw [← hf, ← hf'] at h
    exact ((sameDist_comp_equiv e f).symm.trans h).trans (sameDist_comp_equiv e' f')

/-- The pairs `(b, γ)` are the samples of the circuit for the secret `s`. -/
private def samples (s : Fin 1 → BitVec k) : (BitVec k × BitVec k) ≃
    (((i : Fin 1) → (xorEncoding 2 k).Sharing (s i)) ×
      (Fin (goubinB2A k).randCount → BitVec k)) where
  toFun q := (fun i => ⟨![s i ^^^ q.1, q.1], by
    change xorSum _ = s i
    rw [xorSum_two]
    simp [BitVec.xor_assoc]⟩, fun _ => q.2)
  invFun q := ((q.1 0).1 1, q.2 (0 : Fin 1))
  left_inv _ := rfl
  right_inv q := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun (i : Fin 1) => ?_)
    · rw [Subsingleton.elim i 0]
      have h : (q.1 0).1 0 ^^^ (q.1 0).1 1 = s 0 := (xorSum_two _).symm.trans (q.1 0).2
      funext j
      match j with
      | 0 =>
        refine (congrArg (· ^^^ (q.1 0).1 1) h).symm.trans ?_
        simp [BitVec.xor_assoc]
      | 1 => rfl
    · rw [Subsingleton.elim i 0]

private theorem sameDist_secretObs_iff (P : Finset (Fin 10)) (s s' : Fin 1 → BitVec k) :
    SameDist
      (((goubinB2A k).toGadget (wordInterp k)).secretObs (xorEncoding 2 k) (P.map (wire k)) s)
      (((goubinB2A k).toGadget (wordInterp k)).secretObs (xorEncoding 2 k) (P.map (wire k)) s') ↔
      SameDist (obs P (s 0)) (obs P (s' 0)) := by
  let extend (y : P → BitVec k) (w : P.map (wire k)) : BitVec k :=
    y ⟨(mem_map.mp w.2).choose, (mem_map.mp w.2).choose_spec.1⟩
  let back (y : P.map (wire k) → BitVec k) (i : P) : BitVec k :=
    y ⟨wire k i.1, mem_map_of_mem _ i.2⟩
  have hextend (s : Fin 1 → BitVec k) :
      ((goubinB2A k).toGadget (wordInterp k)).secretObs (xorEncoding 2 k) (P.map (wire k)) s ∘
        samples s = extend ∘ obs P (s 0) := by
    funext q w
    have hw := (mem_map.mp w.2).choose_spec.2
    exact (congrArg (fun v => ((goubinB2A k).toGadget (wordInterp k)).wire v _ _) hw.symm).trans
      (wire_eq _ _ _)
  have hback (s : Fin 1 → BitVec k) :
      back ∘ (((goubinB2A k).toGadget (wordInterp k)).secretObs (xorEncoding 2 k)
        (P.map (wire k)) s ∘ samples s) = obs P (s 0) := by
    funext q i
    exact wire_eq _ _ _
  exact sameDist_iff_of_comp (samples s) (samples s') extend back (hextend s) (hextend s')
    (hback s) (hback s')

/-- The failure sets of the circuit are the failure sets of the table of values. -/
theorem isFailureSet_map (P : Finset (Fin 10)) :
    IsFailureSet ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) (P.map (wire k)) ↔
      Fails k P := by
  constructor
  · rintro ⟨s, s', h⟩
    exact ⟨s 0, s' 0, fun hs => h ((sameDist_secretObs_iff P s s').mpr hs)⟩
  · rintro ⟨s, s', h⟩
    exact ⟨fun _ => s, fun _ => s', fun hs =>
      h ((sameDist_secretObs_iff P (fun _ => s) (fun _ => s')).mp hs)⟩

end GoubinExact

end Masking

