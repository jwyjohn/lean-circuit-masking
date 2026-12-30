/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitTree

/-!
# A uniform depth obstruction for serial row folds
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

/-- A width with precisely the given positive number of rounds. -/
theorem rounds {n : ℕ} (hn : 1 ≤ n) :
    ksRounds (2^n+1) = n ∧ Nat.clog 2 (2^n+1) + 1 ≤ n+2 := by
  constructor
  · simp [ksRounds,Nat.clog_pow 2 n (by decide),max_eq_left hn]
  · have h : 2^n+1 ≤ 2^(n+1) := by
      rw [pow_succ]
      have : 0 < 2^n := by positivity
      omega
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega

/-- An explicit choice of shares and width defeats any fixed coefficients. -/
theorem witness (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧
      c * Nat.clog 2 n * (Nat.clog 2 k + 1) + d*n < n*ksRounds k := by
  let h := 4*c+d+1
  let n := 2^(h+h)
  have p := Nat.lt_two_pow_self (n := h)
  have h₁ : 1 ≤ h := by unfold h; omega
  have h₂ : h*h < n := by
    unfold n
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt p p
  have hn : 2 ≤ n := by nlinarith
  obtain ⟨r,u⟩ := rounds (show 1 ≤ n by omega)
  refine ⟨n,2^n+1,hn,?_⟩
  rw [r,show Nat.clog 2 n = h+h from Nat.clog_pow 2 _ (by decide)]
  have big : c*(h+h)*2+d < n := by
    have : 4*c+d+1 = h := rfl
    nlinarith
  calc
    _ ≤ c*(h+h)*(2*n) + d*n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = (c*(h+h)*2+d)*n := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right big (by omega)

/-- The logarithmic term plus a linear term cannot bound these circuits jointly. -/
theorem no_bound (f : ∀ n k, Rec.Circuit n k)
    (h : ∀ n k, 2 ≤ n → n*ksRounds k ≤ (f n k).depth (fun _ => 1)) (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧ c*Nat.clog 2 n*(Nat.clog 2 k+1)+d*n < (f n k).depth (fun _ => 1) := by
  obtain ⟨n,k,hn,w⟩ := witness c d
  exact ⟨n,k,hn,w.trans_le (h n k hn)⟩

end Masking.PINIConv.UnitDepth
