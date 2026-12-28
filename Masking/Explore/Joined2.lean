/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.Refresh.Randomness
public import Masking.Explore.Refresh4.Main

/-!
# Randomness of a strong Boolean refresh

The output simulation bound applies to every positive word width.
For four shares the minimum at order three is four random bits at width one
and three random words at every larger width.
-/

@[expose] public section

namespace Masking.Joined

/-- A correct full-order SNI refresh needs at least one random word per share
after the first. The bound applies to every layout and every share count. -/
theorem randCount_ge {n k : ℕ} (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hI : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0))
    (hS : IsSNI (c.toGadget (wordInterp k)) (n - 1)) :
    n - 1 ≤ c.randCount := by
  apply c.le_randCount_of_xorRefresh hk hS
  intro x r i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hI x r 0

/-- At width at least two, three is the least random word count among all
correct 3-SNI refresh circuits for four Boolean shares. -/
theorem isLeast_randCount_four_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ IsStrongRefresh c} 3 := by
  obtain ⟨c, hr, _, hc⟩ := exists_refresh_four_three_random k hk
  refine ⟨⟨c, hr, hc⟩, ?_⟩
  rintro r ⟨a, rfl, hI, hS⟩
  exact randCount_ge (by omega) a hI hS

private theorem complexity_of_least {k r : ℕ}
    (h : IsLeast {s | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = s ∧ IsStrongRefresh c} r)
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4}
    (hc : IsSNIImpl (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k) (fun s _ => s 0) 3 c)
    (hr : c.randCount = r) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k)
      id 3 MaskedCircuit.randCount = r := by
  have hid : (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) = fun s _ => s 0 :=
    funext fun s => funext fun i => congrArg s (Subsingleton.elim i 0)
  rw [hid]
  apply le_antisymm
  · simpa only [hr] using sniComplexity_le _ _ _ _ MaskedCircuit.randCount hc
  apply le_minCost_iff.mpr
  intro a ha
  have lower : r ≤ a.randCount := h.2 ⟨a, rfl, ((isSNIImpl_iff a).mp ha).2⟩
  exact_mod_cast lower

/-- The minimum over well-formed four-share refresh circuits at order three
is three random words for every width of at least two. -/
theorem sniComplexity_xorRefresh_four (k : ℕ) (hk : 2 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k)
      id 3 MaskedCircuit.randCount = 3 := by
  simpa using complexity_of_least (isLeast_randCount_four_of_two_le k hk)
    (fourRefresh_isSNIImpl k hk) (fourRefresh_randCount k)

/-- For one-bit words the well-formed ring refresh attains the minimum of
four random bits at order three. -/
theorem sniComplexity_xorRefresh_four_one :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp 1) (xorEncoding 4 1) (xorEncoding 4 1)
      id 3 MaskedCircuit.randCount = 4 := by
  simpa using complexity_of_least isLeast_randCount_four_one (ringRefresh_four_isSNIImpl 1) rfl

end Masking.Joined
