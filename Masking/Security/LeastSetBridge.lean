/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Folklore.Intersection
public import Masking.Tools.FastCheck.Support
public import Masking.Explore.Refresh4.Affine

/-!
# Shares needed for simulation

On the full product of input shares, a share occurs in every simulation family
exactly when changing it alone can change the observation law. For finitely many
inputs this family permits simulation. For XOR-affine observations the cancellation
test gives the same family.
-/

@[expose] public section

namespace Masking

variable {ι V R Ω : Type*} {n : ℕ}

/-- The intersection of all simulation families equals the support, even for
infinitely many inputs. In that case the intersection need not permit simulation. -/
theorem FastCheck.leastShares_eq_simSupport [Fintype R] [DecidableEq Ω]
    (obs : (ι → Fin n → V) → R → Ω) :
    FastCheck.leastShares obs = simSupport obs := by
  classical
  funext i
  ext j
  rw [FastCheck.leastShares, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · intro h
    by_contra hj
    have := h _ (simulatable_of_not_dependsOnShare (mt mem_simSupport.mpr hj))
    simp at this
  · exact fun hj _ hs => hs.simSupport_subset i hj

variable {P : Type*} {k m : ℕ} [DecidableEq ι] [Fintype ι] [Fintype P]
  {obs : (ι → Fin n → BitVec k) → (Fin m → BitVec k) → P → BitVec k}

/-- For an XOR-affine observation, the shares that fail cancellation form the support. -/
theorem neededShares_eq_simSupport (h : IsXorAffineObs obs) :
    neededShares obs = simSupport obs :=
  eq_simSupport_of_isLeast
    ⟨(simulatable_iff_neededShares h _).mpr fun _ => Finset.Subset.refl _,
      fun _ hs => neededShares_subset hs⟩

/-- The cancellation test and the least family used by the verified checker agree. -/
theorem neededShares_eq_leastShares (h : IsXorAffineObs obs) :
    neededShares obs = FastCheck.leastShares obs :=
  (neededShares_eq_simSupport h).trans (FastCheck.leastShares_eq_simSupport obs).symm

end Masking
