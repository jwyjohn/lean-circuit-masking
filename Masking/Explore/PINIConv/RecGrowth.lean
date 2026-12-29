/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecChain
public import Masking.Explore.PINIConv.RecWidth
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Strict growth comparisons at fixed width

The bounds compare each circuit size and random word count directly
with the corresponding cost of the other circuit.
-/

@[expose] public section

namespace Masking.PINIConv

open Asymptotics Filter

namespace Rec

/-- At fixed width both costs of the first circuit family are little o of
the corresponding costs of the second as the share count tends to infinity. -/
def CostIsLittleO (c d : ∀ n k, Circuit n k) (k : ℕ) : Prop :=
  ((fun n => ((c n k).size : ℝ)) =o[atTop] fun n => ((d n k).size : ℝ)) ∧
  ((fun n => ((c n k).randCount : ℝ)) =o[atTop] fun n => ((d n k).randCount : ℝ))

private theorem Chain.cubic {n q g w : ℕ} (h : Chain n q g w) (hn : 2 ≤ n) (hq : 1 ≤ q) :
    n ^ 3 ≤ g ∧ n ^ 3 ≤ 4 * w := by
  have hd : n ≤ 2 * (n - 1) := by omega
  rw [pow_succ' n 2]
  constructor
  · refine le_trans ?_ h.gates
    apply Nat.le_succ_of_le
    rw [← Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right ((n - 1) * 3) hq
    rw [Nat.mul_assoc] at this
    exact Nat.mul_le_mul_right _ (by omega)
  · have := pairs n
    have := Nat.le_mul_of_pos_left (n * (n - 1) / 2) hq
    refine le_trans ?_ (Nat.mul_le_mul_left 4 h.words)
    rw [show 4 * ((n - 1) * (n + q * (n * (n - 1) / 2))) =
      2 * (n - 1) * (2 * (n + q * (n * (n - 1) / 2))) by ring]
    exact Nat.mul_le_mul hd (by omega)

private theorem square_cube :
    (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) =o[atTop] fun n => ((n ^ 3 : ℕ) : ℝ) := by
  simpa [Function.comp_def] using
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 2 < 3 by decide)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem chain_growth (k q : ℕ) (d : ∀ n k, Circuit n k) (hq : 1 ≤ q)
    (hc : ∀ n, 2 ≤ n → Chain n q (d n k).size (d n k).randCount) :
    CostIsLittleO recA2B d k := by
  have hg : IsBigOAtTop (fun n => n ^ 3) (fun n => (d n k).size) :=
    (isBigOAtTop_iff _ _).mpr ⟨1, 2, fun n hn => by simpa using ((hc n hn).cubic hn hq).1⟩
  have hw : IsBigOAtTop (fun n => n ^ 3) (fun n => (d n k).randCount) :=
    (isBigOAtTop_iff _ _).mpr ⟨4, 2, fun n hn => ((hc n hn).cubic hn hq).2⟩
  exact ⟨((recA2B_size_quadratic k).1.trans_isLittleO square_cube).trans_isBigO hg,
    ((recA2B_randCount_quadratic k).1.trans_isLittleO square_cube).trans_isBigO hw⟩

private theorem smaller {f g : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n < g n) : IsBigOAtTop f g := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  exact (isBigOAtTop_iff _ _).mpr ⟨1, m, fun n hn => by simpa using (hm n hn).le⟩

end Rec

/-- At every fixed width both costs grow more slowly than those of the prefix chain. -/
theorem recA2B_cost_isLittleO_ksCgvA2B (k : ℕ) : Rec.CostIsLittleO recA2B ksCgvA2B k :=
  Rec.chain_growth k (2 * ksRounds k) ksCgvA2B (by have := one_le_ksRounds k; omega)
    (fun n => Rec.prefix_chain n k)

/-- At every fixed width both costs grow more slowly than those of the ripple chain. -/
theorem recA2B_cost_isLittleO_cgvA2B (k : ℕ) : Rec.CostIsLittleO recA2B cgvA2B k :=
  Rec.chain_growth k (max k 1) cgvA2B (by omega) (fun n _ => Rec.ripple_chain n k)

/-- At every fixed width both costs grow more slowly than those of the prefix B2A chain. -/
theorem recB2A_cost_isLittleO_ksB2A (k : ℕ) : Rec.CostIsLittleO recB2A ksB2A k :=
  ⟨((recB2A_size_quadratic k).1.trans_isLittleO Rec.square_cube).trans_isBigO
      (ksB2A_size_cubic k).2,
    ((recB2A_randCount_quadratic k).1.trans_isLittleO Rec.square_cube).trans_isBigO
      (ksB2A_randCount_cubic k).2⟩

/-- At every fixed width both costs grow more slowly than the corresponding BCZ costs. -/
theorem recB2A_cost_isLittleO_bczB2A (k : ℕ) : Rec.CostIsLittleO recB2A bczB2A k := by
  obtain ⟨hg, hw⟩ := recB2A_cost_isLittleO_ksB2A k
  have h := ksB2A_eventually_lt k
  exact ⟨hg.trans_isBigO (Rec.smaller (h.mono fun _ hn => hn.1)),
    hw.trans_isBigO (Rec.smaller (h.mono fun _ hn => hn.2.2.1))⟩

/-- At every fixed width both costs grow more slowly than the corresponding Coron costs. -/
theorem recB2A_cost_isLittleO_coronB2A (k : ℕ) : Rec.CostIsLittleO recB2A coronB2A k := by
  obtain ⟨hg, hw⟩ := recB2A_cost_isLittleO_ksB2A k
  have h := ksB2A_eventually_lt k
  exact ⟨hg.trans_isBigO (Rec.smaller (h.mono fun _ hn => hn.2.1)),
    hw.trans_isBigO (Rec.smaller (h.mono fun _ hn => hn.2.2.2))⟩

end Masking.PINIConv
