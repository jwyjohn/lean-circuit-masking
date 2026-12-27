/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Conversions
import Mathlib.Tactic.FinCases

/-!
# A probing-secure conversion with a shorter random source

At width `d + 2` the source is a uniform word of width `d + 1`.
The random input port receives this word extended by a zero high bit.
The circuit masks the low bits of the second input share. Its top bit
does not enter the borrow chain of any result bit.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The program clears the high bit of the second share before the mixed branch. -/
def shortMaskB2ABody (d : ℕ) :
    BuildM (wordSignature (d + 2)) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let u ← Word.psi a r
  let t ← Word.xor u a
  let m ← Word.const ((BitVec.allOnes (d + 1)).setWidth (d + 2))
  let v ← Word.and b m
  let g ← Word.xor r v
  let p ← Word.psi a g
  let y ← Word.xor p t
  pure [[y, b]]

/-- The word circuit has one random port. The gadget below specifies its source. -/
def shortMaskB2ACircuit (d : ℕ) :
    MaskedCircuit (wordSignature (d + 2)) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (shortMaskB2ABody d)

/-- The sample type has one fewer bit than the data word. All original wires,
including the random port and the mask constant, remain observable. -/
def shortMaskB2A (d : ℕ) :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec (d + 2)) (BitVec (d + 1)) (Option (Wire 3 9)) where
  wire w x r := ((shortMaskB2ACircuit d).toGadget (wordInterp (d + 2))).wire w x
    (fun _ => r.setWidth (d + 2))
  out := (shortMaskB2ACircuit d).out

/-- The program has valid wires and allocates one random port. -/
theorem shortMaskB2A_buildOk (d : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (shortMaskB2ABody d) = true := rfl

/-- The count includes the constant gate and the AND with that constant. -/
theorem shortMaskB2A_size (d : ℕ) : (shortMaskB2ACircuit d).size = 9 := rfl

/-- The low `k` bits of the second argument suffice at width `k + 1`. -/
theorem goubinPhi_low {k : ℕ} (a b : BitVec (k + 1)) :
    goubinPhi a ((b.setWidth k).setWidth (k + 1)) = goubinPhi a b := by
  let c := (b.setWidth k).setWidth (k + 1)
  have h (i : ℕ) (hi : i ≤ k) : borrow (a ^^^ c) c i = borrow (a ^^^ b) b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [borrow_xor_self_succ, borrow_xor_self_succ, ih (by omega)]
      have he : c.getLsbD i = b.getLsbD i := by
        simp [c, show i < k by omega, show i < k + 1 by omega]
      rw [he]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_goubinPhi _ _ i hi, getLsbD_goubinPhi _ _ i hi, h i (by omega)]

namespace ShortMask

variable {d : ℕ}

private abbrev Data (d : ℕ) := BitVec (d + 2)
private abbrev Coin (d : ℕ) := BitVec (d + 1)

private def low (b : Data d) : Data d := (b.setWidth (d + 1)).setWidth (d + 2)

private theorem mask_eq (b : Data d) :
    b &&& (BitVec.allOnes (d + 1)).setWidth (d + 2) = low b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [low, hi, Bool.and_comm]

private def values (a b : Data d) (z : Coin d) : List (Data d) :=
  let r := z.setWidth (d + 2)
  let g := r ^^^ low b
  [a, b, r, a ^^^ r, goubinPhi a r, goubinPhi a r ^^^ a,
    (BitVec.allOnes (d + 1)).setWidth (d + 2), low b, g, a ^^^ g,
    goubinPhi a g, goubinB2AFn a (low b) r]

private theorem gateValues (d : ℕ) (i : Fin 9) :
    (shortMaskB2A d).wire (some (.gate i)) =
      (fun x z => (values (x 0 0) (x 0 1) z).getD (3 + i.val) 0) := by
  funext x z
  let s := (freshRand (σ := wordSignature (d + 2)) 2 (BuildState.empty _ 3)).2
  let r := z.setWidth (d + 2)
  let v := (shortMaskB2ACircuit d).inputVec x (fun _ => r)
  have h : Word.TraceList (wordInterp (d + 2)) s v [x 0 0, x 0 1, r] :=
    Word.TraceList.inputs _ s rfl v
  have h := h.push .xor [0,2] rfl (by simp)
  have h := h.push .sub [3,2] rfl (by simp)
  have h := h.push .xor [4,0] rfl (by simp)
  have h := h.push (.const ((BitVec.allOnes (d + 1)).setWidth (d + 2))) [] rfl (by simp)
  have h := h.push .and [1,6] rfl (by simp)
  have h := h.push .xor [2,7] rfl (by simp)
  have h := h.push .xor [0,8] rfl (by simp)
  have h := h.push .sub [9,8] rfl (by simp)
  have t : Word.TraceList (wordInterp (d + 2)) (shortMaskB2ABody d).run'.2 v
      (values (x 0 0) (x 0 1) z) := by
    unfold values
    simp only [← mask_eq]
    exact h.push .xor [10,5] rfl (by simp)
  exact (t.gate i).trans (List.getElem_eq_getD _)

private theorem result (a b : Data d) (z : Coin d) :
    goubinB2AFn a (low b) (z.setWidth (d + 2)) = (a ^^^ b) - b :=
  (goubinB2AFn_eq _ _ _).trans (goubinPhi_low a b)

end ShortMask

open ShortMask

variable {d : ℕ}

/-- The conversion keeps the second share for every choice of the short mask. -/
theorem shortMaskB2A_output (x : Fin 1 → Fin 2 → BitVec (d + 2)) (z : BitVec (d + 1)) :
    (shortMaskB2A d).output x z 0 = ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1] := by
  funext j
  fin_cases j
  · exact (congrFun (congrFun (gateValues d 8) x) z).trans (result (x 0 0) (x 0 1) z)
  · rfl

/-- The sum of the output shares is the original Boolean secret. -/
theorem shortMaskB2A_implements (d : ℕ) :
    Implements (shortMaskB2A d) (xorEncoding 2 (d + 2)) (addEncoding 2 (BitVec (d + 2))) id := by
  intro x z i
  rw [Subsingleton.elim i 0, shortMaskB2A_output]
  simp [addEncoding, Fin.sum_univ_two, xorEncoding, xorSum_two]

namespace ShortMask

private abbrev Shares (d : ℕ) := Fin 1 → Fin 2 → Data d

private def pair (s b : Data d) : Shares d := fun _ => ![s ^^^ b, b]

private def Safe (f : Shares d → Coin d → Data d) : Prop :=
  ∀ s t, SameDist (fun p : Data d × Coin d => f (pair s p.1) p.2)
    (fun p : Data d × Coin d => f (pair t p.1) p.2)

private def xorPerm {k : ℕ} (a : BitVec k) : Equiv.Perm (BitVec k) where
  toFun b := a ^^^ b
  invFun b := a ^^^ b
  left_inv b := by simp [← BitVec.xor_assoc]
  right_inv b := by simp [← BitVec.xor_assoc]

private theorem first (f : Data d → Coin d → Data d) :
    Safe (fun x r => f (x 0 0) r) := by
  let e (s : Data d) := (xorPerm s).prodCongr (Equiv.refl (Coin d))
  intro s t
  exact (sameDist_comp_equiv (e s) (Function.uncurry f)).trans
    (sameDist_comp_equiv (e t) (Function.uncurry f)).symm

private theorem second (f : Data d → Coin d → Data d) :
    Safe (fun x r => f (x 0 1) r) :=
  fun _ _ => SameDist.refl _

-- For any fixed second share, XOR on the low bits permutes the short coins.
private theorem mixed (f : Data d → Data d → Data d) :
    Safe (fun x r => f (x 0 0) (r.setWidth (d + 2) ^^^ low (x 0 1))) := by
  let e (s : Data d) := (xorPerm s).prodShear (fun b => xorPerm (b.setWidth (d + 1)))
  let g := fun p : Data d × Coin d => f p.1 (p.2.setWidth (d + 2))
  have he (s : Data d) :
      (fun p : Data d × Coin d => f (s ^^^ p.1) (p.2.setWidth (d + 2) ^^^ low p.1)) =
        g ∘ e s := by
    funext p
    change _ = f (s ^^^ p.1) ((p.1.setWidth (d + 1) ^^^ p.2).setWidth (d + 2))
    rw [BitVec.xor_comm _ p.2, BitVec.setWidth_xor]
    rfl
  intro s t
  change SameDist (fun p : Data d × Coin d =>
      f (s ^^^ p.1) (p.2.setWidth (d + 2) ^^^ low p.1))
    (fun p : Data d × Coin d => f (t ^^^ p.1) (p.2.setWidth (d + 2) ^^^ low p.1))
  rw [he, he]
  exact (sameDist_comp_equiv (e s) g).trans (sameDist_comp_equiv (e t) g).symm

private theorem finalWire (d : ℕ) : Safe (d := d) (fun x z =>
    goubinB2AFn (x 0 0) (low (x 0 1)) (z.setWidth (d + 2))) := by
  have uniform (s : Data d) : IsUniform (fun b : Data d => s - b) :=
    isUniform_of_bijective (Function.Involutive.bijective (fun b => by simp))
  intro s t
  simp only [result, pair, Matrix.cons_val_zero, Matrix.cons_val_one, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero]
  exact (uniform s).fst.sameDist (uniform t).fst

private theorem safeWire (d : ℕ) (w : Option (Wire 3 9)) : Safe ((shortMaskB2A d).wire w) := by
  rcases w with _ | (i | i)
  · exact second (fun _ _ => default)
  · fin_cases i
    · exact first (fun a _ => a)
    · exact second (fun b _ => b)
    · exact second (fun _ z => z.setWidth (d + 2))
  · rw [gateValues d i]
    fin_cases i
    · exact first (fun a z => a ^^^ z.setWidth (d + 2))
    · exact first (fun a z => goubinPhi a (z.setWidth (d + 2)))
    · exact first (fun a z => goubinPhi a (z.setWidth (d + 2)) ^^^ a)
    · exact second (fun _ _ => (BitVec.allOnes (d + 1)).setWidth (d + 2))
    · exact second (fun b _ => low b)
    · exact mixed (fun _ g => g)
    · exact mixed (· ^^^ ·)
    · exact mixed goubinPhi
    · exact finalWire d

private abbrev Samples (s : Fin 1 → Data d) :=
  ((i : Fin 1) → (xorEncoding 2 (d + 2)).Sharing (s i)) × Coin d

private theorem sampleLaw (f : Shares d → Coin d → Data d) (s : Fin 1 → Data d) :
    SameDist (fun p : Samples s => f (fun i => (p.1 i).val) p.2)
      (fun p : Data d × Coin d => f (pair (s 0) p.1) p.2) := by
  let e := (Equiv.piUnique (fun i => (xorEncoding 2 (d + 2)).Sharing (s i))).trans
    ((xorSharingEquiv 1 (d + 2) (s 0)).trans (Equiv.funUnique (Fin 1) (Data d)))
  apply sameDist_of_equiv (e.prodCongr (Equiv.refl (Coin d)))
  intro p
  have hx : pair (s 0) ((p.1 0).val 1) = (fun i => (p.1 i).val) := by
    funext i
    rw [Subsingleton.elim i 0]
    have he : xorSum (p.1 0).val = s 0 := (p.1 0).property
    rw [xorSum_two] at he
    funext j
    fin_cases j
    · change s 0 ^^^ (p.1 0).val 1 = (p.1 0).val 0
      simpa [BitVec.xor_assoc] using congrArg (· ^^^ (p.1 0).val 1) he.symm
    · rfl
  exact congrArg (fun x => f x p.2) hx

end ShortMask

/-- For every width `d + 2`, one uniform word of width `d + 1` suffices
for first-order probing security with uniform Boolean input sharings. -/
theorem shortMaskB2A_isProbingSecure (d : ℕ) :
    IsProbingSecure (shortMaskB2A d) (xorEncoding 2 (d + 2)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w s t
  exact (sampleLaw _ s).trans ((safeWire d w (s 0) (t 0)).trans (sampleLaw _ t).symm)

/-- The short source gives the same uniform output law on uniform inputs. -/
theorem shortMaskB2A_uniform (d : ℕ) :
    UniformOnSharings (shortMaskB2A d) (xorEncoding 2 (d + 2))
      (addEncoding 2 (BitVec (d + 2))) id :=
  IsProbingSecure.uniform_conversion (shortMaskB2A_isProbingSecure d)
    (shortMaskB2A_implements d) (xorEncoding_isSurjective 1 _)

end Masking
