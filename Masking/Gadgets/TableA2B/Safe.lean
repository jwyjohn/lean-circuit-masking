/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Exec
public import Masking.Gadgets.KoggeStone.Track

/-!
# Wire values that do not depend on the secret

A sample point of this file is a triple `(x, b, w)`: the secret `x`, the arithmetic mask `b`, and
one random word `w`. The input shares are `x - b` and `b`.

A wire value is *safe* when its distribution over `(b, w)` is the same for all secrets.

## Main definitions

* `Masking.Tab.Safe`: the property of a wire value.
* `Masking.Tab.inp`: the input vector of the circuit for a sample point.

## Main statements

* `Masking.Tab.Safe.of_injective`: a value is safe when it is a function of a permutation
  of `(b, w)`. The permutation can depend on the secret.
* `Masking.Tab.isProbingSecure_of_good`: if all wires are safe, then the circuit is first-order
  probing secure.
-/

@[expose] public section

namespace Masking.Tab

open Cslib.Circuits
open Chunk (low rep)

variable {K d : ℕ}

/-- A sample point: the secret, the arithmetic mask, and the random word. -/
abbrev Smp (K : ℕ) := BitVec K × BitVec K × BitVec K

/-- The distribution over the mask and the random word is the same for all secrets. -/
def Safe (f : Smp K → BitVec K) : Prop :=
  ∀ x x', SameDist (fun p : BitVec K × BitVec K => f (x, p)) (fun p => f (x', p))

/-- A check of all sample points decides if a value is safe. -/
instance Safe.decidable (f : Smp K → BitVec K) : Decidable (Safe f) := by
  unfold Safe
  infer_instance

/-- A function of a permutation of `(b, w)` is safe. -/
theorem Safe.of_injective {f : Smp K → BitVec K} (F : BitVec K × BitVec K → BitVec K)
    (e : BitVec K → BitVec K × BitVec K → BitVec K × BitVec K) (he : ∀ x, Function.Injective (e x))
    (h : ∀ p, f p = F (e p.1 p.2)) : Safe f := by
  have key (x : BitVec K) : SameDist (fun p : BitVec K × BitVec K => f (x, p)) F := by
    rw [show (fun p : BitVec K × BitVec K => f (x, p)) =
      F ∘ Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (he x)) from
      funext fun p => h (x, p)]
    exact sameDist_comp_equiv _ F
  exact fun x x' => (key x).trans (key x').symm

/-- A value that does not use the secret. -/
theorem Safe.free {f : Smp K → BitVec K} (F : BitVec K → BitVec K → BitVec K)
    (h : ∀ p, f p = F p.2.1 p.2.2) : Safe f :=
  .of_injective (fun q => F q.1 q.2) (fun _ q => q) (fun _ _ _ h => h) h

/-- A value that uses the first input share and the random word. -/
theorem Safe.share {f : Smp K → BitVec K} (F : BitVec K → BitVec K → BitVec K)
    (h : ∀ p, f p = F (p.1 - p.2.1) p.2.2) : Safe f := by
  refine .of_injective (fun q => F q.1 q.2) (fun x q => (x - q.1, q.2)) (fun x q q' h => ?_) h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext ((BitVec.sub_right_inj x).mp h1) h2

/-- A value that the arithmetic mask hides with an XOR. -/
theorem Safe.boolean {f : Smp K → BitVec K} (F : BitVec K → BitVec K → BitVec K)
    (M : BitVec K → BitVec K → BitVec K) (h : ∀ p, f p = F (M p.1 p.2.2 ^^^ p.2.1) p.2.2) :
    Safe f := by
  refine .of_injective (fun q => F q.1 q.2) (fun x q => (M x q.2 ^^^ q.1, q.2))
    (fun x q q' h => ?_) h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h2] at h1
  exact Prod.ext ((BitVec.xor_right_inj _).mp h1) h2

/-- A value that uses the mask `b` and the word `X - w * S`. The word `S` is invertible. -/
theorem Safe.arith {c : ℕ} {S : BitVec K} (hS : S = 1 + S <<< c) {f : Smp K → BitVec K}
    (F : BitVec K → BitVec K → BitVec K) (X : BitVec K → BitVec K)
    (h : ∀ p, f p = F p.2.1 (X p.1 - p.2.2 * S)) : Safe f := by
  refine .of_injective (fun q => F q.1 q.2) (fun x q => (q.1, X x - q.2 * S))
    (fun x q q' h => ?_) h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Chunk.injective_sub_mul hS (X x) h2)

/-- A value that uses the table entry for the address `X - w` and the word `b - Y`. The word `Y` can
use the random word. -/
theorem Safe.entry (c : ℕ) {f : Smp K → BitVec K} (F : BitVec K → BitVec K → BitVec K)
    (X : BitVec K → BitVec K) (Y : BitVec K → BitVec K → BitVec K)
    (h : ∀ p, f p = F (p.2.1 - Y p.1 p.2.2) ((low c (X p.1 - p.2.2) + p.2.2) ^^^ low c p.2.2)) :
    Safe f := by
  refine .of_injective (fun q => F q.1 q.2)
    (fun x q => (q.1 - Y x q.2, (low c (X x - q.2) + q.2) ^^^ low c q.2)) (fun x q q' h => ?_) h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h2 : q.2 = q'.2 := Chunk.injective_entry c (X x) h2
  rw [h2] at h1
  exact Prod.ext ((BitVec.sub_left_inj _).mp h1) h2

/-! ### Circuits with one random word -/

/-- The input vector for a sample point: the shares `x - b` and `b`, and the random word `w`. -/
abbrev inp (p : Smp K) : Fin (1 * 2 + 1) → BitVec K :=
  Word.inputs (fun _ : Fin 1 => ![p.1 - p.2.1, p.2.1]) (fun _ : Fin 1 => p.2.2)

variable {z : State K d (1 * 2 + 1)}

/-- The wire 0 is the first input share. -/
theorem has_a (z : State K d (1 * 2 + 1)) : Has inp z 0 (fun p => p.1 - p.2.1) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 1) z.size), fun p =>
    (valAt_input z (inp p) 0 (by decide)).trans
      (inputs_share (fun _ : Fin 1 => ![p.1 - p.2.1, p.2.1]) (fun _ : Fin 1 => p.2.2) 0 0
        (by decide))⟩

/-- The wire 1 is the second input share. -/
theorem has_b (z : State K d (1 * 2 + 1)) : Has inp z 1 (fun p => p.2.1) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 1) z.size), fun p =>
    (valAt_input z (inp p) 1 (by decide)).trans
      (inputs_share (fun _ : Fin 1 => ![p.1 - p.2.1, p.2.1]) (fun _ : Fin 1 => p.2.2) 0 1
        (by decide))⟩

/-- The wire 2 is the random word. -/
theorem has_w (z : State K d (1 * 2 + 1)) : Has inp z 2 (fun p => p.2.2) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 1) z.size), fun p =>
    (valAt_input z (inp p) 2 (by decide)).trans
      (inputs_rand (fun _ : Fin 1 => ![p.1 - p.2.1, p.2.1]) (fun _ : Fin 1 => p.2.2) 0
        (by decide))⟩

/-- A program without gates is good. -/
theorem good_of_size_zero (z : State K d (1 * 2 + 1)) (hz : z.size = 0) : Good inp Safe z := by
  intro i hi
  rw [hz] at hi
  match i, hi with
  | 0, _ => exact .share (fun u _ => u) (has_a z).val
  | 1, _ => exact .free (fun u _ => u) (has_b z).val
  | 2, _ => exact .free (fun _ v => v) (has_w z).val

/-- If all wires are safe, then the circuit is first-order probing secure. -/
theorem isProbingSecure_of_good
    (body : BuildM (tableSignature K d) (1 * 2 + 1) (List (List WireId)))
    (h : Good inp Safe body.run'.2) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (tableInterp K d))
      (addEncoding 2 (BitVec K)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w x x'
  let G := (MaskedCircuit.build 1 2 2 1 1 body).toGadget (tableInterp K d)
  cases w with
  | none =>
    exact sameDist_of_equiv (((KS.sharingEquiv x).trans (KS.sharingEquiv x').symm).prodCongr
      (Equiv.refl _)) fun _ => rfl
  | some w =>
    change Wire (1 * 2 + 1) body.run'.2.size at w
    have hw : Wire.toId w < 1 * 2 + 1 + body.run'.2.size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    let E (y : Fin 1 → BitVec K) :
        ((i : Fin 1) → (addEncoding 2 (BitVec K)).Sharing (y i)) × (Fin 1 → BitVec K) ≃
          BitVec K × BitVec K := (KS.sharingEquiv y).prodCongr (Equiv.funUnique (Fin 1) (BitVec K))
    have hv (y : Fin 1 → BitVec K) (q : BitVec K × BitVec K) :
        G.wire (some w) (fun i => (((E y).symm q).1 i).1) ((E y).symm q).2 =
          valAt body.run'.2 (inp (y 0, q)) (Wire.toId w) := by
      have e := wire_val (o := 2) body (fun i => (((E y).symm q).1 i).1) ((E y).symm q).2
        (Wire.toId w)
      rw [resolve_toId] at e
      refine e.trans (congrArg (fun v => valAt body.run'.2 v (Wire.toId w)) ?_)
      refine congrArg₂ Word.inputs (funext fun i => ?_) rfl
      rw [Subsingleton.elim i 0]
      rfl
    have key (y : Fin 1 → BitVec K) :
        SameDist (fun p : ((i : Fin 1) → (addEncoding 2 (BitVec K)).Sharing (y i)) ×
          (Fin 1 → BitVec K) => G.wire (some w) (fun i => (p.1 i).1) p.2)
          (fun q : BitVec K × BitVec K => valAt body.run'.2 (inp (y 0, q)) (Wire.toId w)) :=
      sameDist_of_equiv (E y) fun p => by rw [← hv y (E y p), Equiv.symm_apply_apply]
    exact ((key x).trans (h _ hw (x 0) (x' 0))).trans (key x').symm

end Masking.Tab
