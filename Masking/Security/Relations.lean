/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Notions

/-!
# Relations between the security notions

## Main statements

* `Masking.IsSNI.isNI`: strong non-interference gives non-interference.
* `Masking.IsPINI.isNI`: probe-isolating non-interference gives non-interference.
* `Masking.IsNI.isProbingSecure`: non-interference and a private encoding give probing security.
* `Masking.IsNI.mono` and the related statements: each notion is monotone in the order `t`.
* `Masking.isNI_of_share_local`: a gadget in which each wire uses at most one share of each
  input is non-interfering for each order.
* `Masking.isPINI_of_index_local`: a gadget in which each wire uses one share index only is
  probe-isolating non-interfering for each order.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}
variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-! ### Monotonicity in the order -/

omit [DecidableEq W] in
theorem IsNI.mono {G : Gadget ι κ nI nO V R W} {t t' : ℕ} (h : IsNI G t) (ht : t' ≤ t) :
    IsNI G t' :=
  fun P hP => h P (hP.trans ht)

theorem IsSNI.mono {G : Gadget ι κ nI nO V R W} {t t' : ℕ} (h : IsSNI G t) (ht : t' ≤ t) :
    IsSNI G t' :=
  fun P O hP => h P O (hP.trans ht)

theorem IsPINI.mono [Fintype κ] {G : Gadget ι κ n n V R W} {t t' : ℕ} (h : IsPINI G t)
    (ht : t' ≤ t) : IsPINI G t' :=
  fun P A hP => h P A (hP.trans ht)

omit [DecidableEq W] in
theorem IsProbingSecure.mono [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t t' : ℕ}
    (h : IsProbingSecure G enc t) (ht : t' ≤ t) : IsProbingSecure G enc t' :=
  fun P hP => h P (hP.trans ht)

/-- Each gadget is non-interfering for the order zero. -/
theorem isNI_zero (G : Gadget ι κ nI nO V R W) : IsNI G 0 := by
  sorry

/-- Each gadget is strongly non-interfering for the order zero. -/
theorem isSNI_zero (G : Gadget ι κ nI nO V R W) : IsSNI G 0 := by
  sorry

/-! ### Implications -/

/-- Strong non-interference gives non-interference. -/
theorem IsSNI.isNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t) : IsNI G t := by
  sorry

/-- Probe-isolating non-interference gives non-interference. -/
theorem IsPINI.isNI [Fintype κ] {G : Gadget ι κ n n V R W} {t : ℕ} (h : IsPINI G t) :
    IsNI G t := by
  sorry

/-- Non-interference and a private encoding give probing security. -/
theorem IsNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  sorry

/-- Strong non-interference and a private encoding give probing security. -/
theorem IsSNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsSNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  sorry

/-- The output shares of a strongly non-interfering gadget are simulatable from no input
shares. Thus each set of at most `t` output shares has a distribution that does not depend on
the input shares. -/
theorem IsSNI.simulatable_outputs {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t)
    (O : Finset (κ × Fin nO)) (hO : O.card ≤ t) :
    Simulatable (G.obs (G.outWires O)) (fun _ => ∅) := by
  sorry

/-! ### Sufficient conditions -/

/-- A gadget in which each wire uses at most one share of each input is non-interfering for
each order. -/
theorem isNI_of_share_local (G : Gadget ι κ nI nO V R W)
    (h : ∀ w, ∃ s : ι → Finset (Fin nI), (∀ i, (s i).card ≤ 1) ∧
      ∀ x x', AgreeOn s x x' → ∀ r, G.wire w x r = G.wire w x' r)
    (t : ℕ) : IsNI G t := by
  sorry

/-- A gadget in which each wire uses one share index only is probe-isolating non-interfering
for each order. The function `idx` gives the share index of each wire. -/
theorem isPINI_of_index_local [Fintype κ] (G : Gadget ι κ n n V R W) (idx : W → Fin n)
    (hwire : ∀ w x x', (∀ i, x i (idx w) = x' i (idx w)) → ∀ r, G.wire w x r = G.wire w x' r)
    (hout : ∀ k j, idx (G.out k j) = j) (t : ℕ) : IsPINI G t := by
  sorry

/-- The gadget that has only its input wires is probe-isolating non-interfering for each
order. -/
theorem isPINI_wiring [Fintype ι] [DecidableEq ι] (t : ℕ) :
    IsPINI (Gadget.wiring ι n V) t := by
  sorry

/-- The gadget that has only its input wires is non-interfering for each order. -/
theorem isNI_wiring [DecidableEq ι] (t : ℕ) : IsNI (Gadget.wiring ι n V) t := by
  sorry

end Masking
