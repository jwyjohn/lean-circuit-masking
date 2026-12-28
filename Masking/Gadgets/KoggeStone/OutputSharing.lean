/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.KoggeStone.Track

/-!
# The output sharing of a first-order conversion

Many first-order conversions from arithmetic masking to Boolean masking keep the second share `r`.
Then the output is a uniform Boolean sharing of the secret when the input is a uniform arithmetic
sharing of the secret. A gadget that follows the conversion can use this as its input distribution.

The result is about the distribution of the output sharing alone. It is not a composition theorem:
it does not describe the joint distribution of the output sharing and of a probed wire.

## Main definitions

* `Masking.Implements.outputSharing`: the output of a correct gadget as a sharing of the result.

## Main statements

* `Masking.isUniform_a2b_outputSharing`: the output sharing is uniform for each secret.
-/

@[expose] public section

namespace Masking

/-- The output `j` of a correct gadget, as a sharing of the result. The sample point `p` has one
sharing of each secret, and the randomness of the gadget. -/
def Implements.outputSharing {ι κ V R W : Type*} {nI nO : ℕ} {G : Gadget ι κ nI nO V R W}
    {encIn : Encoding nI V} {encOut : Encoding nO V} {f : (ι → V) → κ → V}
    (h : Implements G encIn encOut f) (s : ι → V) (j : κ)
    (p : ((i : ι) → encIn.Sharing (s i)) × R) : encOut.Sharing (f s j) :=
  ⟨G.output (fun i => (p.1 i).1) p.2 j,
    (h _ _ j).trans (congrArg (fun s => f s j) (funext fun i => (p.1 i).2))⟩

/-- A correct conversion with two shares that keeps the second share sends a uniform arithmetic
sharing to a uniform Boolean sharing, for each secret. -/
theorem isUniform_a2b_outputSharing {k : ℕ} {R W : Type*} [Fintype R]
    {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}
    (h : Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s))
    (hr : ∀ x r, G.output x r 0 1 = x 0 1) (s : Fin 1 → BitVec k) :
    IsUniform (h.outputSharing s 0) := by
  let e : ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s i)) ≃
      (xorEncoding 2 k).Sharing (s 0) :=
    (KS.sharingEquiv s).trans
      ((Equiv.funUnique (Fin 1) (BitVec k)).symm.trans (xorSharingEquiv 1 k (s 0)).symm)
  have he : h.outputSharing s 0 = fun p => e p.1 := by
    funext p
    apply (xorSharingEquiv 1 k (s 0)).injective
    rw [show e p.1 = (xorSharingEquiv 1 k (s 0)).symm
      ((Equiv.funUnique (Fin 1) (BitVec k)).symm (KS.sharingEquiv s p.1)) from rfl,
      Equiv.apply_symm_apply]
    funext j
    rw [Subsingleton.elim j 0]
    exact hr _ _
  rw [he]
  exact (isUniform_of_bijective e.bijective).fst

end Masking
