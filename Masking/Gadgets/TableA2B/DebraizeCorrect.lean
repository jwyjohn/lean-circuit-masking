/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.KoggeStone.OutputSharing
public import Masking.Gadgets.TableA2B.Cost
public import Masking.Gadgets.TableA2B.Debraize
public import Masking.Gadgets.TableA2B.Steps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The "new method" of Debraize is correct

For `c ≥ 1` and `n ≥ 2`, the file `Masking.Gadgets.TableA2B.Debraize` shows that the circuit
`Masking.debraizeA2B c n` is not first-order probing secure. For the same parameters, this file
shows that the circuit is a correct conversion.

For one chunk with `c ≥ 1` bits, a word has `c` bits. The address of the table has `c + 1` bits, and
the word cannot hold it. This limit comes from the model with one word size. It does not come from
the source. The file `MaskingTest/Gadgets/TableA2B/Eval.lean` evaluates the case `c = 1` and
`n = 1`: the result is not correct. There is no theorem for one chunk.

The loop invariant before the step `i`, with `m` chunks that remain, uses the carry `κ`:

* `β = κ ⊕ ρ`.
* `A + (b ≫ c * i) + (r ‖ … ‖ r) + κ = x ≫ c * i` modulo `2 ^ (c * m)`.
* `B` has the last `c * i` bits of `x ⊕ b ⊕ (r ‖ … ‖ r)`.

## Main statements

* `Masking.debraizeA2B_buildOk`, `Masking.debraizeA2B_size`: the cost is
  `6 * 2 ^ (c + 1) + 17 * n + 9` gates, for `c ≥ 1` and `n ≥ 2`.
* `Masking.debraizeA2B_weightedSize`: the cost when a lookup has the price `L`.
* `Masking.debraizeA2B_implements`: correctness for `c ≥ 1` and `n ≥ 2`.
* `Masking.debraizeA2B_outputSharing_isUniform`: a uniform arithmetic sharing of a secret gives a
  uniform Boolean sharing of the secret, for `c ≥ 1` and `n ≥ 2`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open BuildM (bind_eq)

/-! ### Arithmetic of one step -/

namespace Chunk

variable {K c : ℕ}

/-- A word with at most `t` bits is less than `2 ^ t`. -/
theorem lt_of_low {t : ℕ} {v : BitVec K} (h : low t v = v) : v.toNat < 2 ^ t := by
  rw [← h, toNat_low]
  exact Nat.mod_lt _ (Nat.two_pow_pos t)

/-- A word less than `2 ^ t` has at most `t` bits. -/
theorem low_of_lt {t : ℕ} {v : BitVec K} (h : v.toNat < 2 ^ t) : low t v = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, Nat.mod_eq_of_lt h]

/-- The number of the table entry for the carry `β` and for the chunk `al`. -/
theorem address_toNat (hK : c + 1 ≤ K) {β al : BitVec K} (hβ : low 1 β = β) (hal : low c al = al) :
    (β <<< c ^^^ al).toNat % 2 ^ (c + 1) = al.toNat + β.toNat * 2 ^ c := by
  have h1 := lt_of_low hβ
  have h2 := lt_of_low hal
  have h3 : 2 ^ (c + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  have h4 : β.toNat * 2 ^ c ≤ 1 * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.pow_succ] at h3 ⊢
  rw [BitVec.xor_comm, ← add_shl_eq_xor hal, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show β.toNat * 2 ^ c < 2 ^ K by omega),
    Nat.mod_eq_of_lt (show al.toNat + β.toNat * 2 ^ c < 2 ^ K by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The masked table entry `t = (σ ⊕ (ρ ‖ r))` for a sum `σ` with `c + 1` bits. -/
theorem entry_parts (hK : c + 1 ≤ K) {σ ρ r : BitVec K} (hσ : σ.toNat < 2 ^ (c + 1))
    (hρ : low 1 ρ = ρ) (hr : low c r = r) :
    low 1 (σ >>> c) = σ >>> c ∧ (σ ^^^ (ρ <<< c ^^^ r)) >>> c = σ >>> c ^^^ ρ ∧
      low c (σ ^^^ (ρ <<< c ^^^ r)) = low c σ ^^^ r := by
  have hp := Nat.two_pow_pos c
  refine ⟨low_of_lt ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [Nat.pow_succ] at hσ
    exact Nat.div_lt_of_lt_mul hσ
  · have h1 : (ρ <<< c) >>> c = ρ := by
      have h := join_shr (t := c) (le_refl K) (p := (0 : BitVec K)) (by simp) ρ
      rw [low_width, show (0 : BitVec K) ^^^ ρ <<< c = ρ <<< c from BitVec.zero_xor] at h
      rw [h, ← hρ]
      exact low_low' (by omega) ρ
    have h2 : r >>> c = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_low hr)]
      rfl
    rw [BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, h1, h2]
    simp
  · have h := low_add_shl c 0 ρ
    rw [zero_add] at h
    rw [low_xor, low_xor, h, hr]
    simp

/-- The sum of two chunks and of a carry has `c + 1` bits. -/
theorem sum_lt {u r κ : BitVec K} (hu : low c u = u) (hr : low c r = r) (hκ : low 1 κ = κ) :
    (u + r + κ).toNat < 2 ^ (c + 1) := by
  have h1 := lt_of_low hu
  have h2 := lt_of_low hr
  have h3 := lt_of_low hκ
  have h4 := Nat.mod_le (u.toNat + r.toNat) (2 ^ K)
  have h5 := Nat.mod_le ((u.toNat + r.toNat) % 2 ^ K + κ.toNat) (2 ^ K)
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.pow_succ]
  omega

/-- One step of the addition with a carry: `σ` is the sum in the last chunk. -/
theorem carry_step {m : ℕ} (hM : c * (m + 1) ≤ K) {A y r κ X : BitVec K}
    (h : low (c * (m + 1)) (A + y + rep c r (m + 1) + κ) = low (c * (m + 1)) X)
    {a σ : BitVec K} (ha : a = low (c * (m + 1)) (A + low c y)) (hσ : σ = low c a + r + κ) :
    low c σ = low c X ∧
      low (c * m) (a >>> c + y >>> c + rep c r m + σ >>> c) = low (c * m) (X >>> c) := by
  have hc : c ≤ c * (m + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos m)
  have e : low (c * (m + 1)) (low c σ + (a >>> c + y >>> c + rep c r m + σ >>> c) <<< c) =
      low (c * (m + 1)) (low c X + (X >>> c) <<< c) := by
    have h1 := split c a
    have h2 := split c σ
    have h3 := split c y
    have h4 := rep_succ c r m
    have e1 : low c σ + (a >>> c + y >>> c + rep c r m + σ >>> c) <<< c =
        a + ((y >>> c) <<< c + rep c r (m + 1) + κ) := by
      rw [hσ] at h2 ⊢
      simp only [BitVec.shiftLeft_eq_mul_twoPow] at h1 h2 h4 ⊢
      linear_combination h1 + h2 - h4
    have e2 : A + low c y + ((y >>> c) <<< c + rep c r (m + 1) + κ) =
        A + y + rep c r (m + 1) + κ := by
      linear_combination h3
    rw [split, ← h, e1, ha, low_add_left, e2]
  rw [add_shl_eq_xor (low_low le_rfl σ), add_shl_eq_xor (low_low le_rfl X)] at e
  constructor
  · have e := congrArg (low c) e
    rwa [join_low hc (low_low le_rfl σ), join_low hc (low_low le_rfl X)] at e
  · have e := congrArg (fun v : BitVec K => v >>> c) e
    rwa [join_shr hM (low_low le_rfl σ), join_shr hM (low_low le_rfl X), Nat.mul_succ,
      Nat.add_sub_cancel] at e

end Chunk

/-! ### The loop -/

namespace Tab

open Chunk (low rep)

variable {c n : ℕ}

/-- The sample point of the file `Masking.Gadgets.TableA2B.Safe`: secret, mask, random word. -/
abbrev toSmp (c n : ℕ) (p : DSmp (c * n)) : Smp (c * n) := (p.1 0 0 + p.1 0 1, p.1 0 1, p.2 0)

/-- The loop invariant before the step `i`, with `m` chunks that remain. See the module
documentation. -/
structure DebraizeInv (z : State (c * n) (c + 1) (1 * 2 + 2)) (q : WireId × TabState) (m i : ℕ)
    (κ fA : DSmp (c * n) → BitVec (c * n)) : Prop where
  bit : ∀ p, low 1 (κ p) = κ p
  sum : ∀ p, low (c * m) (fA p + p.1 0 1 >>> (c * i) + rep c (maskR c n p) m + κ p) =
    low (c * m) ((p.1 0 0 + p.1 0 1) >>> (c * i))
  β : Has dinp z q.1 fun p => κ p ^^^ maskρ c n p
  A : Has dinp z q.2.A fA
  R : Has dinp z q.2.R fun p => p.1 0 1 >>> (c * i)
  B : Has dinp z q.2.B fun p => low (c * i) (masked c n (toSmp c n p))

private theorem low_maskρ (p : DSmp (c * n)) : low 1 (maskρ c n p) = maskρ c n p :=
  Chunk.low_low (le_refl 1) (p.2 1)

/-- The value of the table at the masked address. -/
private theorem debraizeVal_eq (hK : c + 1 ≤ c * n) {κ al : BitVec (c * n)} (hκ : low 1 κ = κ)
    (hal : low c al = al) (p : DSmp (c * n)) :
    debraizeVal c (maskR c n) (maskρ c n) (maskρr c n)
      (((κ ^^^ maskρ c n p) <<< c ^^^ al).toNat % 2 ^ (c + 1)) p =
      (al + maskR c n p + κ) ^^^ maskρr c n p := by
  have hβ : low 1 (κ ^^^ maskρ c n p) = κ ^^^ maskρ c n p := by
    rw [Chunk.low_xor, hκ, low_maskρ]
  have h := Chunk.lt_of_low hal
  rw [Chunk.address_toNat hK hβ hal, debraizeVal, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt h, Nat.zero_add,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- One step of the loop keeps the invariant. -/
theorem run_debraizeInv {m i : ℕ} (hK : c + 1 ≤ c * n) (hn : m + 1 + i = n)
    {z : State (c * n) (c + 1) (1 * 2 + 2)} {μ : WireId} {ts : List WireId} {q : WireId × TabState}
    {κ fA : DSmp (c * n) → BitVec (c * n)} (hμ : Has dinp z μ fun _ => lowMask (c * n) c)
    (ht : HasTable dinp z ts (debraizeVal c (maskR c n) (maskρ c n) (maskρr c n)))
    (hq : DebraizeInv z q (m + 1) i κ fA) :
    ∃ q' z' κ' fA', debraizeStep c μ ts (m + 1) i q z = (q', z') ∧ Step z z' 15 0 ∧
      DebraizeInv z' q' m (i + 1) κ' fA' := by
  obtain ⟨q', _, z', e, h, _, hβ, hA, hR, hB⟩ :=
    run_debraizeStep (m + 1) i hμ ht hq.β hq.A hq.R hq.B
  -- The values for one sample point.
  let a (p : DSmp (c * n)) := low (c * (m + 1)) (fA p + low c (p.1 0 1 >>> (c * i)))
  let σ (p : DSmp (c * n)) := low c (a p) + maskR c n p + κ p
  have hr (p : DSmp (c * n)) : low c (maskR c n p) = maskR c n p := Chunk.low_low le_rfl _
  have ht (p) : stepEntry c (m + 1) (debraizeVal c (maskR c n) (maskρ c n) (maskρr c n))
      (fun p => κ p ^^^ maskρ c n p) fA (fun p => p.1 0 1 >>> (c * i)) p =
      σ p ^^^ maskρr c n p :=
    debraizeVal_eq hK (hq.bit p) (Chunk.low_low le_rfl (a p)) p
  have hσ (p) := Chunk.entry_parts hK
    (Chunk.sum_lt (Chunk.low_low le_rfl (a p)) (hr p) (hq.bit p)) (low_maskρ p) (hr p)
  have hs (p) := Chunk.carry_step (Nat.mul_le_mul_left c (show m + 1 ≤ n by omega)) (hq.sum p)
    (a := a p) (σ := σ p) rfl rfl
  refine ⟨q', z', fun p => σ p >>> c, _, e, h, fun p => (hσ p).1, fun p => ?_, hβ.congr fun p => ?_,
    hA, hR.congr fun p => shift_succ c i _, hB.congr fun p => ?_⟩
  · have := (hs p).2
    rwa [shift_succ, shift_succ] at this
  · rw [ht]
    exact (hσ p).2.1
  · rw [ht, show low c (σ p ^^^ maskρr c n p) = low c (σ p) ^^^ maskR c n p from (hσ p).2.2,
      (hs p).1]
    exact (congrArg (fun v : BitVec (c * n) =>
      low (c * i) (masked c n (toSmp c n p)) ^^^ v <<< (c * i))
      (collected_eq hn (toSmp c n p))).trans (Chunk.collect_eq _)

/-- The loop converts all chunks. -/
theorem run_debraizeLoopInv (hK : c + 1 ≤ c * n) (m i : ℕ) (hn : m + i = n)
    {z : State (c * n) (c + 1) (1 * 2 + 2)} {μ : WireId} {ts : List WireId} {q : WireId × TabState}
    {κ fA : DSmp (c * n) → BitVec (c * n)} (hμ : Has dinp z μ fun _ => lowMask (c * n) c)
    (ht : HasTable dinp z ts (debraizeVal c (maskR c n) (maskρ c n) (maskρr c n)))
    (hq : DebraizeInv z q m i κ fA) :
    ∃ q' z', debraizeLoop c μ ts m i q z = (q', z') ∧ Step z z' (15 * m) 0 ∧
      Has dinp z' q'.2.B fun p => masked c n (toSmp c n p) := by
  induction m generalizing i z q κ fA with
  | zero =>
    refine ⟨q, z, rfl, .refl z, hq.B.congr fun p => ?_⟩
    rw [show i = n by omega, Chunk.low_width]
  | succ m ih =>
    obtain ⟨q₁, z₁, _, _, e₁, h₁, i₁⟩ := run_debraizeInv hK hn hμ ht hq
    obtain ⟨q₂, z₂, e₂, h₂, hB⟩ := ih (i + 1) (by omega) (hμ.mono h₁) (ht.mono h₁) i₁
    exact ⟨q₂, z₂, bind_eq e₁ e₂, (h₁.trans h₂).cast (by omega) rfl, hB⟩

/-- The complete program: outputs and cost. -/
theorem run_debraizeOutput (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    ∃ o z, (debraizeA2BBody c n).run' = ([[o, 1]], z) ∧ z.size = 6 * 2 ^ (c + 1) + 17 * n + 9 ∧
      z.ok = true ∧ z.nextRand = 2 ∧ Has dinp z o (fun p => (p.1 0 0 + p.1 0 1) ^^^ p.1 0 1) ∧
      Has dinp z 1 (fun p => p.1 0 1) := by
  have hK : c + 1 ≤ c * n := by
    have := Nat.mul_le_mul_left c hn
    omega
  obtain ⟨μ, rr, ts, q, z₀, h, run⟩ := run_debraizeStart c n
  have inv : DebraizeInv z₀ q n 0 (fun _ => 0)
      (fun p => p.1 0 0 - rep c (maskR c n p) n) := by
    refine ⟨fun _ => by simp, fun p => ?_, h.β.congr fun p => by simp, h.A,
      h.R.congr fun p => by simp, h.B.congr fun p => ?_⟩
    · rw [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.ushiftRight_zero]
      congr 1
      ring
    · apply BitVec.eq_of_toNat_eq
      rw [Chunk.toNat_low, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
      rfl
  obtain ⟨q', z₁, e₁, h₁, hB⟩ := run_debraizeLoopInv hK n 0 (Nat.add_zero n) h.μ h.table inv
  obtain ⟨z₂, e₂, h₂, v₂⟩ := hB.xor (h.rr.mono h₁)
  have s := h₁.trans h₂
  refine ⟨_, z₂, run _ (bind_eq e₁ <| bind_eq e₂ rfl), ?_, s.ok.trans h.ok, s.rand.trans h.rand,
    v₂.congr fun p => ?_, ?_⟩
  · rw [s.size, h.size]
    omega
  · rw [masked, BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm (rep c (maskR c n p) n),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · exact ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 2) z₂.size), fun p =>
      (valAt_input z₂ (dinp p) 1 (by decide)).trans (inputs_share p.1 p.2 0 1 (by decide))⟩

end Tab

/-! ### The results -/

/-- The builder finds no error. -/
theorem debraizeA2B_buildOk (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    MaskedCircuit.buildOk 1 2 2 1 2 (debraizeA2BBody c n) = true := by
  obtain ⟨o, z, e, _, ok, rand, ho, hb⟩ := Tab.run_debraizeOutput c n hc hn
  exact Tab.buildOk_two e ok rand ho.lt hb.lt

/-- The cost is `6 * 2 ^ (c + 1) + 17 * n + 9` gates. A lookup counts as one gate. -/
theorem debraizeA2B_size (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (debraizeA2B c n).size = 6 * 2 ^ (c + 1) + 17 * n + 9 := by
  obtain ⟨o, z, e, h, _⟩ := Tab.run_debraizeOutput c n hc hn
  exact (Tab.size_build e).trans h

/-- The conversion uses two random words. -/
theorem debraizeA2B_randCount (c n : ℕ) : (debraizeA2B c n).randCount = 2 := rfl

/-- The conversion has one lookup for each chunk. -/
theorem debraizeA2B_lookupCount (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (debraizeA2B c n).countOps (fun op => op.isLookup) = n := by
  obtain ⟨o, z, e, _, ok, _⟩ := Tab.run_debraizeOutput c n hc hn
  exact (Tab.opCount_debraizeBody c n).build (by rw [e]; exact ok)

/-- The cost when a lookup has the price `L` and each other gate has the price 1. The cost includes
the computation of the table: `6 * 2 ^ (c + 1)` gates. -/
theorem debraizeA2B_weightedSize (c n L : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    (debraizeA2B c n).weightedSize (tableCost L) = 6 * 2 ^ (c + 1) + (16 + L) * n + 9 := by
  have h := weightedSize_tableCost (debraizeA2B c n) (debraizeA2B_lookupCount c n hc hn) L
  rw [debraizeA2B_size c n hc hn] at h
  rw [Nat.add_mul]
  omega

/-- The value of the output shares. The random words have no effect on them. -/
theorem debraizeA2B_output (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (x : Fin 1 → Fin 2 → BitVec (c * n)) (ρ : Fin 2 → BitVec (c * n)) :
    ((debraizeA2B c n).toGadget (tableInterp (c * n) (c + 1))).output x ρ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  obtain ⟨o, z, e, _, _, _, ho, hb⟩ := Tab.run_debraizeOutput c n hc hn
  refine (Tab.output_two e x ρ).trans ?_
  exact congrArg₂ (fun u v => ![u, v]) (ho.val (x, ρ)) (hb.val (x, ρ))

/-- **The "new method" of Debraize is correct** for `c ≥ 1` and `n ≥ 2`: the conversion keeps the
secret. For the same parameters it is not first-order probing secure. See
`Masking.debraizeA2B_not_isProbingSecure`. -/
theorem debraizeA2B_implements (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    Implements ((debraizeA2B c n).toGadget (tableInterp (c * n) (c + 1)))
      (addEncoding 2 (BitVec (c * n))) (xorEncoding 2 (c * n)) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, debraizeA2B_output c n hc hn x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- For each secret, a uniform arithmetic sharing of the secret and uniform random words give a
uniform Boolean sharing of the secret. This is a statement about the output shares only. The circuit
is not first-order probing secure. See `Masking.debraizeA2B_not_isProbingSecure`. -/
theorem debraizeA2B_outputSharing_isUniform (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (s : Fin 1 → BitVec (c * n)) :
    IsUniform ((debraizeA2B_implements c n hc hn).outputSharing s 0) :=
  isUniform_a2b_outputSharing (debraizeA2B_implements c n hc hn)
    (fun x ρ => congrFun (debraizeA2B_output c n hc hn x ρ) 1) s

end Masking
