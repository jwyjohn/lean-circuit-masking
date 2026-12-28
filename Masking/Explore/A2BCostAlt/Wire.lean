/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Carry

/-!
# Distributions of the carry wires

At a fixed secret, the propagate share masked by `r` is a permutation of `r`.
At fixed input shares, both XOR results of `combine` are permutations of the
fresh word under the hypotheses of `runCombine`. These permutations preserve
low prefixes. The final output XOR cancels the shifted fresh mask.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ} {R V : Type} [Fintype R] [DecidableEq V]

/-- Sample an observation at secret `x` using the second share and the randomness. -/
def sample (f : BitVec k → BitVec k → R → V) (x : BitVec k) (s : BitVec k × R) : V :=
  f (x - s.1) s.1 s.2

/-- Single probe security for an observation of arithmetic shares. -/
def Secure (f : BitVec k → BitVec k → R → V) : Prop :=
  ∀ x y, SameDist (sample f x) (sample f y)

/-- A word wire in the circuit with one fresh word. -/
abbrev Signal (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k

/-- A function of two uniform coordinates obtained by successive permutations is secure. -/
theorem secure_pair (u : BitVec k → BitVec k → BitVec k) (v : Signal k)
    (hu : ∀ x, Function.Bijective fun r => u (x - r) r)
    (hv : ∀ a r, Function.Bijective (v a r)) (g : BitVec k → BitVec k → V) :
    Secure (fun a r γ => g (u a r) (v a r γ)) := by
  let e (x : BitVec k) := (Equiv.ofBijective _ (hu x)).prodShear
    (fun r => Equiv.ofBijective _ (hv (x - r) r))
  intro x y
  exact (sameDist_comp_equiv (e x) (Function.uncurry g)).trans
    (sameDist_comp_equiv (e y) (Function.uncurry g)).symm

/-- A function of the second share and fresh word is secure. -/
theorem secure_second (g : BitVec k → BitVec k → V) : Secure (fun _ r γ => g r γ) :=
  fun _ _ => SameDist.refl _

/-- A function of the first share and fresh word is secure. -/
theorem secure_first (g : BitVec k → BitVec k → V) : Secure (fun a _ γ => g a γ) :=
  secure_pair (fun a _ => a) (fun _ _ γ => γ)
    (fun _ => Function.Involutive.bijective (by intro r; simp))
    (fun _ _ => Function.bijective_id) g

/-- The low `i` bits agree. -/
def Low (i : ℕ) (u v : BitVec k) : Prop := ∀ j, j < i → u.getLsbD j = v.getLsbD j

/-- Output bit `i` uses only input bits strictly below `i`. -/
def Earlier (f : BitVec k → BitVec k) : Prop :=
  ∀ i, i < k → ∀ u v, Low i u v → (f u).getLsbD i = (f v).getLsbD i

/-- Bit `i` is input bit `i` XOR a function of the earlier bits. -/
def Triangular (f : BitVec k → BitVec k) : Prop := Earlier (fun u => f u ^^^ u)

variable {f g : BitVec k → BitVec k}

/-- A triangular map preserves equality of low prefixes. -/
theorem Triangular.low (hf : Triangular f) {i : ℕ} (hi : i ≤ k)
    {u v : BitVec k} (h : Low i u v) : Low i (f u) (f v) := by
  intro j hj
  have e := hf j (by omega) u v (fun l hl => h l (by omega))
  simpa only [BitVec.getLsbD_xor, h j hj, Bool.xor_left_inj] using e

/-- A triangular map is a permutation. -/
theorem Triangular.bijective (hf : Triangular f) : Function.Bijective f := by
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
  intro u v he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := hf i hi u v (fun j hj => ih j hj (by omega))
    simpa only [BitVec.getLsbD_xor, he, Bool.xor_right_inj] using e

/-- The identity is triangular. -/
theorem triangular_id : Triangular (fun u : BitVec k => u) := by
  intro i hi u v h
  simp

/-- XOR with a constant on the left is triangular. -/
theorem triangular_pad (c : BitVec k) : Triangular (fun u => c ^^^ u) := by
  intro i hi u v h
  simp [BitVec.xor_assoc]

/-- XOR with a constant on the right is triangular. -/
theorem triangular_pad_right (c : BitVec k) : Triangular (fun u => u ^^^ c) := by
  simpa only [BitVec.xor_comm c] using triangular_pad c

/-- XOR with a word computed from earlier bits preserves triangularity. -/
theorem Triangular.xor (hf : Triangular f) (hg : Earlier g) :
    Triangular (fun u => f u ^^^ g u) := by
  intro i hi u v h
  have e := hf i hi u v h
  simp only [BitVec.getLsbD_xor] at e ⊢
  rw [Bool.xor_right_comm, e, hg i hi u v h, Bool.xor_right_comm]

/-- A positive shift makes the AND term of the update depend on earlier bits only. -/
theorem Triangular.shift_and (hf : Triangular f) (c : BitVec k) {d : ℕ} (hd : 0 < d) :
    Earlier (fun u => c &&& (f u <<< d)) := by
  intro i hi u v h
  by_cases he : i < d
  · simp [he]
  · simp [hf.low hi.le h (i-d) (by omega)]

/-- The masked update is triangular in the fresh word. -/
theorem triangular_act (hf : Triangular f) (hg : Triangular g) (P : BitVec k)
    {d : ℕ} (hd : 0 < d) : Triangular (fun γ => act d P (f γ) (g γ)) :=
  hf.xor (hg.shift_and P hd)

/-- The constant term at each distance is triangular in the fresh word. -/
theorem triangular_bias (a r : BitVec k) (e : ℕ) : Triangular (fun γ => bias a r γ e) := by
  induction e with
  | zero =>
    exact triangular_act (triangular_pad_right (a &&& r)) triangular_id _ (by decide : 0 < 1)
  | succ e ih => exact triangular_act ih ih _ (Nat.two_pow_pos e)

/-- A masked carry word is triangular in the fresh word. -/
theorem triangular_carryOut (a r : BitVec k) (n : ℕ) :
    Triangular (fun γ => carryOut a r γ n) :=
  triangular_pad_right ((goubinU a r n &&& (a ^^^ r)) ^^^ (a &&& r))

/-- A triangular map of the fresh word gives a secure wire. -/
theorem secure_triangular {z : Signal k} (hz : ∀ a r, Triangular (z a r)) : Secure z :=
  secure_pair (fun _ r => r) z (fun _ => Function.bijective_id)
    (fun a r => (hz a r).bijective) (fun _ b => b)

/-- A triangular map of the second share at each fixed secret gives a secure wire. -/
theorem secure_share {u : BitVec k → BitVec k → BitVec k}
    (hu : ∀ x, Triangular (fun r => u (x - r) r)) :
    Secure (fun a r (_ : BitVec k) => u a r) :=
  secure_pair u (fun _ _ γ => γ) (fun x => (hu x).bijective)
    (fun _ _ => Function.bijective_id) (fun b _ => b)

/-- At fixed secret the first share is triangular in the second share. -/
theorem triangular_sub (x : BitVec k) : Triangular (fun r => x - r) := by
  intro i hi u v h
  have hb : borrow x u i = borrow x v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [borrow_succ, borrow_succ, h i (by omega), ih (by omega) (fun j hj => h j (by omega))]
  simp only [BitVec.getLsbD_xor, getLsbD_sub_eq_borrow _ _ i hi, hb]
  cases u.getLsbD i <;> cases v.getLsbD i <;> simp

/-- The unmasked propagate word uses only earlier bits of the second share. -/
theorem earlier_prop (x : BitVec k) (e : ℕ) :
    Earlier (fun r => propWord (x - r) r e) := by
  induction e with
  | zero => exact triangular_sub x
  | succ e ih =>
    intro i hi u v h
    have h₁ := ih i hi u v h
    have hl := Nat.sub_le i (2 ^ e)
    have h₂ := ih _ (hl.trans_lt hi) u v (fun j hj => h j (hj.trans_le hl))
    simp only [propWord, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, h₁, h₂]

/-- The propagate share masked by `r` is a permutation of `r` at each secret. -/
theorem triangular_prop (x : BitVec k) (e : ℕ) :
    Triangular (fun r => propWord (x - r) r e ^^^ r) := by
  unfold Triangular
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using earlier_prop x e

/-- A truncated carry recursion uses only earlier bits of the second share. -/
theorem earlier_carry (x : BitVec k) (n : ℕ) :
    Earlier (fun r => goubinU (x - r) r n) := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro i hi u v h
    cases i with
    | zero => simp [goubinU]
    | succ i =>
      have ha := (triangular_sub x).low hi.le h i (by omega)
      have hu := ih i (by omega) u v (fun j hj => h j (by omega))
      simp [goubinU, ha, hu, h i (by omega)]

end Masking.A2BCostAlt
