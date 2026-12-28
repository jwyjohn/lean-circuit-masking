/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Exec
public import Masking.Security.Notions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The flaw of the "new method" of Debraize

The circuit is `Masking.debraizeA2B c n`, for words with `n` chunks of `c` bits.
The file `Masking.Gadgets.TableA2B.Circuit` gives the circuit and its source.

Van Beirendonck, D'Anvers, and Verbauwhede (TCHES 2021, Section 4.2) describe the flaw. The full
address of a lookup has two parts: the masked carry, and a chunk with `c` bits. This file uses the
second part only, and calls it the address without the carry. This part is the value of one wire.

**Explanation (not a theorem of this file).** The mask `r` is the same in each chunk. The conversion
subtracts the word `r ‖ … ‖ r` from the arithmetic share in one operation. Thus a borrow goes from
the first chunk to the second chunk. The address of the second lookup without the carry is
`x₁ - r - [x₀ < r]` modulo `2 ^ c`, with the chunks `x₀` and `x₁` of the secret. For `x₀ = 0` the
mask `r + [x₀ < r]` is not uniform modulo `2 ^ c`.

**The proof.** It uses the secrets `0` and `2 ^ c`. For the secret `0`, the address without the
carry can be `0`. For the secret `2 ^ c`, it is never `0`. Thus this wire has different
distributions for the two secrets.

## Main definitions

* `Masking.Tab.secondAddress`: the address of the second lookup without the carry, as a function of
  the shares and of the random word.

## Main statements

* `Masking.Tab.run_debraizeBody`: the circuit has a wire with the value `Masking.Tab.secondAddress`.
* `Masking.Tab.secondAddress_zero`: this value is zero for the secret `0`, for one choice of the
  shares and of the random word.
* `Masking.Tab.secondAddress_ne_zero`: this value is not zero for the secret `2 ^ c`.
* `Masking.debraizeA2B_not_isProbingSecure`: the circuit is not first-order probing secure, for each
  chunk size `c ≥ 1` and for each number of chunks `n ≥ 2`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open BuildM (bind_eq)

namespace Tab

open Chunk (low rep)

/-! ### The values of the wires -/

section Run

variable {K c N : ℕ} {X : Type*} {inp : X → Fin N → BitVec K} {z : State K (c + 1) N}

private theorem good_true (z : State K (c + 1) N) : Good inp (fun _ => True) z :=
  fun _ _ => trivial

/-- The content of the table with two halves. -/
def debraizeVal (c : ℕ) (r ρ ρr : X → BitVec K) (j : ℕ) (x : X) : BitVec K :=
  (BitVec.ofNat K (j % 2 ^ c) + r x + (BitVec.ofNat K (j / 2 ^ c) ^^^ ρ x)) ^^^ ρr x

/-- Build the table with two halves. -/
theorem run_debraizeTable {r ρ ρr : WireId} {fr fρ fρr : X → BitVec K} (hr : Has inp z r fr)
    (hρ : Has inp z ρ fρ) (hρr : Has inp z ρr fρr) :
    ∃ ts z', (List.range (2 ^ (c + 1))).mapM (debraizeEntry c r ρ ρr) z = (ts, z') ∧
      Step z z' (6 * 2 ^ (c + 1)) 0 ∧ HasTable inp z' ts (debraizeVal c fr fρ fρr) := by
  obtain ⟨ts, z', e, h, _, hl, hv⟩ := run_table (P := fun _ => True) (g := 6)
    (T := debraizeVal c fr fρ fρr) (entry := debraizeEntry c r ρ ρr) (List.range (2 ^ (c + 1)))
    (good_true z) (by
      intro u l hu _ j
      obtain ⟨z₁, e₁, h₁, v₁⟩ := run_const (inp := inp) u (BitVec.ofNat K (j / 2 ^ c))
      obtain ⟨z₂, e₂, h₂, v₂⟩ := v₁.xor ((hρ.mono hu).mono h₁)
      obtain ⟨z₃, e₃, h₃, v₃⟩ := run_const (inp := inp) z₂ (BitVec.ofNat K (j % 2 ^ c))
      have h₁₃ := (h₁.trans h₂).trans h₃
      obtain ⟨z₄, e₄, h₄, v₄⟩ := v₃.add ((hr.mono hu).mono h₁₃)
      obtain ⟨z₅, e₅, h₅, v₅⟩ := v₄.add ((v₂.mono h₃).mono h₄)
      have h₁₅ := (h₁₃.trans h₄).trans h₅
      obtain ⟨z₆, e₆, h₆, v₆⟩ := v₅.xor ((hρr.mono hu).mono h₁₅)
      exact ⟨_, z₆, bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ e₆,
        h₁₅.trans h₆, good_true z₆, v₆⟩)
  rw [List.length_range] at hl h
  refine ⟨ts, z', e, h.cast (Nat.mul_comm _ _) rfl, hl, fun j hj => ?_⟩
  have := hv j hj (by rw [List.length_range, ← hl]; exact hj)
  rwa [List.getElem_range] at this

/-- The address without the carry in one step. -/
def stepLow (c m : ℕ) (fA fR : X → BitVec K) (x : X) : BitVec K :=
  low c (low (c * m) (fA x + low c (fR x)))

/-- The table entry that one step reads. -/
def stepEntry (c m : ℕ) (T : ℕ → X → BitVec K) (fβ fA fR : X → BitVec K) (x : X) : BitVec K :=
  T ((fβ x <<< c ^^^ stepLow c m fA fR x).toNat % 2 ^ (c + 1)) x

/-- One step of the conversion. The wire `al` is the address without the carry. -/
theorem run_debraizeStep (m i : ℕ) {μ : WireId} {ts : List WireId} {q : WireId × TabState}
    {T : ℕ → X → BitVec K} {fβ fA fR fB : X → BitVec K} (hμ : Has inp z μ fun _ => lowMask K c)
    (ht : HasTable inp z ts T) (hβ : Has inp z q.1 fβ) (hA : Has inp z q.2.A fA)
    (hR : Has inp z q.2.R fR) (hB : Has inp z q.2.B fB) :
    ∃ q' al z', debraizeStep c μ ts m i q z = (q', z') ∧ Step z z' 15 0 ∧
      Has inp z' al (stepLow c m fA fR) ∧
      Has inp z' q'.1 (fun x => stepEntry c m T fβ fA fR x >>> c) ∧
      Has inp z' q'.2.A (fun x => low (c * m) (fA x + low c (fR x)) >>> c) ∧
      Has inp z' q'.2.R (fun x => fR x >>> c) ∧
      Has inp z' q'.2.B (fun x =>
        fB x ^^^ (low c (stepEntry c m T fβ fA fR x) ^^^ low c (fR x)) <<< (c * i)) := by
  obtain ⟨z₁, e₁, h₁, v₁⟩ := hR.and hμ
  obtain ⟨z₂, e₂, h₂, v₂⟩ := (hA.mono h₁).add v₁
  obtain ⟨z₃, e₃, h₃, v₃⟩ := run_const (inp := inp) z₂ (lowMask K (c * m))
  obtain ⟨z₄, e₄, h₄, v₄⟩ := (v₂.mono h₃).and v₃
  have s₄ := ((h₁.trans h₂).trans h₃).trans h₄
  obtain ⟨z₅, e₅, h₅, v₅⟩ := v₄.and (hμ.mono s₄)
  have s₅ := s₄.trans h₅
  obtain ⟨z₆, e₆, h₆, v₆⟩ := (hβ.mono s₅).shl c
  obtain ⟨z₇, e₇, h₇, v₇⟩ := v₆.xor (v₅.mono h₆)
  have s₇ := (s₅.trans h₆).trans h₇
  obtain ⟨z₈, e₈, h₈, v₈⟩ := (ht.mono s₇).lookup v₇
  obtain ⟨z₉, e₉, h₉, v₉⟩ := v₈.shr c
  have s₉ := (s₇.trans h₈).trans h₉
  obtain ⟨z₁₀, e₁₀, h₁₀, v₁₀⟩ := (v₈.mono h₉).and (hμ.mono s₉)
  have t₁₀ := (((((((h₂.trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈).trans
    h₉).trans h₁₀
  obtain ⟨z₁₁, e₁₁, h₁₁, v₁₁⟩ := v₁₀.xor (v₁.mono t₁₀)
  obtain ⟨z₁₂, e₁₂, h₁₂, v₁₂⟩ := v₁₁.shl (c * i)
  have s₁₂ := ((s₉.trans h₁₀).trans h₁₁).trans h₁₂
  obtain ⟨z₁₃, e₁₃, h₁₃, v₁₃⟩ := (hB.mono s₁₂).xor v₁₂
  have t₁₃ := ((((((((h₅.trans h₆).trans h₇).trans h₈).trans h₉).trans h₁₀).trans h₁₁).trans
    h₁₂).trans h₁₃)
  obtain ⟨z₁₄, e₁₄, h₁₄, v₁₄⟩ := (v₄.mono t₁₃).shr c
  obtain ⟨z₁₅, e₁₅, h₁₅, v₁₅⟩ := (hR.mono ((s₁₂.trans h₁₃).trans h₁₄)).shr c
  have t₁₅ := (((h₁₀.trans h₁₁).trans h₁₂).trans h₁₃).trans h₁₄
  have t₅ := (((h₆.trans h₇).trans h₈).trans h₉).trans t₁₅
  exact ⟨(_, ⟨_, _, _⟩), _, z₁₅,
    bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <| bind_eq e₆ <|
      bind_eq e₇ <| bind_eq e₈ <| bind_eq e₉ <| bind_eq e₁₀ <| bind_eq e₁₁ <| bind_eq e₁₂ <|
      bind_eq e₁₃ <| bind_eq e₁₄ <| bind_eq e₁₅ rfl,
    ((s₁₂.trans h₁₃).trans h₁₄).trans h₁₅, (v₅.mono t₅).mono h₁₅, (v₉.mono t₁₅).mono h₁₅,
    v₁₄.mono h₁₅, v₁₅, (v₁₃.mono h₁₄).mono h₁₅⟩

/-- The loop has no invalid wire. This lemma does not give the values. -/
theorem run_debraizeLoop (m i : ℕ) {μ : WireId} {ts : List WireId} {q : WireId × TabState}
    {T : ℕ → X → BitVec K} {fβ fA fR fB : X → BitVec K} (hμ : Has inp z μ fun _ => lowMask K c)
    (ht : HasTable inp z ts T) (hβ : Has inp z q.1 fβ) (hA : Has inp z q.2.A fA)
    (hR : Has inp z q.2.R fR) (hB : Has inp z q.2.B fB) :
    ∃ q' z' gB, debraizeLoop c μ ts m i q z = (q', z') ∧ Step z z' (15 * m) 0 ∧
      Has inp z' q'.2.B gB := by
  induction m generalizing i z q fβ fA fR fB with
  | zero => exact ⟨q, z, _, rfl, .refl z, hB⟩
  | succ m ih =>
    obtain ⟨q₁, _, z₁, e₁, h₁, _, hβ, hA, hR, hB⟩ :=
      run_debraizeStep (m + 1) i hμ ht hβ hA hR hB
    obtain ⟨q₂, z₂, _, e₂, h₂, hB⟩ := ih (i + 1) (hμ.mono h₁) (ht.mono h₁) hβ hA hR hB
    exact ⟨q₂, z₂, _, bind_eq e₁ e₂, (h₁.trans h₂).cast (by omega) rfl, hB⟩

end Run

/-! ### The address of the second lookup -/

/-- The address of the second lookup without the carry, for the shares `a` and `b` and for the
random word `w`. The mask of a chunk is `r = low c w`. -/
def secondAddress (c n : ℕ) (a b w : BitVec (c * n)) : BitVec (c * n) :=
  low c (low (c * (n - 1))
    (low (c * n) (a - rep c (low c w) n + low c b) >>> c + low c (b >>> c)))

/-- A sample point: the two input shares and the two random words. -/
abbrev DSmp (K : ℕ) := (Fin 1 → Fin 2 → BitVec K) × (Fin 2 → BitVec K)

/-- The input vector for a sample point. -/
abbrev dinp {K : ℕ} (p : DSmp K) : Fin (1 * 2 + 2) → BitVec K := Word.inputs p.1 p.2

private theorem has_input {K d : ℕ} (z : State K d (1 * 2 + 2)) (i : ℕ) (hi : i < 1 * 2 + 2) :
    Has dinp z i (fun p => dinp p ⟨i, hi⟩) :=
  ⟨Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _), fun p => valAt_input z (dinp p) i hi⟩

/-- The mask `r` of a chunk. -/
abbrev maskR (c n : ℕ) (p : DSmp (c * n)) : BitVec (c * n) := low c (p.2 0)

/-- The mask `ρ` of the carry. -/
abbrev maskρ (c n : ℕ) (p : DSmp (c * n)) : BitVec (c * n) := p.2 1 &&& 1

/-- The mask `ρ ‖ r` of a table entry. -/
abbrev maskρr (c n : ℕ) (p : DSmp (c * n)) : BitVec (c * n) := maskρ c n p <<< c ^^^ maskR c n p

/-- The wires and their values before the loop. -/
structure DebraizeStart (c n : ℕ) (z : State (c * n) (c + 1) (1 * 2 + 2)) (μ rr : WireId)
    (ts : List WireId) (q : WireId × TabState) : Prop where
  size : z.size = 6 * 2 ^ (c + 1) + 2 * n + 8
  rand : z.nextRand = 2
  ok : z.ok = true
  μ : Has dinp z μ fun _ => lowMask (c * n) c
  table : HasTable dinp z ts (debraizeVal c (maskR c n) (maskρ c n) (maskρr c n))
  rr : Has dinp z rr fun p => rep c (maskR c n p) n
  β : Has dinp z q.1 (maskρ c n)
  A : Has dinp z q.2.A fun p => p.1 0 0 - rep c (maskR c n p) n
  R : Has dinp z q.2.R fun p => p.1 0 1
  B : Has dinp z q.2.B fun _ => 0

/-- The program is the start and then the loop. -/
theorem run_debraizeStart (c n : ℕ) : ∃ μ rr ts q z, DebraizeStart c n z μ rr ts q ∧
    ∀ r, (debraizeLoop c μ ts n 0 q >>= fun q => Tab.xor q.2.B rr >>= fun x =>
      pure [[x, 1]]) z = r → (debraizeA2BBody c n).run' = r := by
  let K := c * n
  obtain ⟨y₁, f₁, k₁⟩ := run_rand (BuildState.empty (tableSignature K (c + 1)) (1 * 2 + 2)) 2
  obtain ⟨y₂, f₂, k₂⟩ := run_rand y₁ 2
  rw [show y₁.nextRand = 1 from k₁.rand] at f₂
  have ha (z : State K (c + 1) (1 * 2 + 2)) : Has dinp z 0 (fun p => p.1 0 0) :=
    (has_input z 0 (by decide)).congr fun p => inputs_share p.1 p.2 0 0 (by decide)
  have hb (z : State K (c + 1) (1 * 2 + 2)) : Has dinp z 1 (fun p => p.1 0 1) :=
    (has_input z 1 (by decide)).congr fun p => inputs_share p.1 p.2 0 1 (by decide)
  have hw (z : State K (c + 1) (1 * 2 + 2)) : Has dinp z 2 (fun p => p.2 0) :=
    (has_input z 2 (by decide)).congr fun p => inputs_rand p.1 p.2 0 (by decide)
  have hv (z : State K (c + 1) (1 * 2 + 2)) : Has dinp z 3 (fun p => p.2 1) :=
    (has_input z 3 (by decide)).congr fun p => inputs_rand p.1 p.2 1 (by decide)
  obtain ⟨z₁, e₁, h₁, v₁⟩ := run_const (inp := dinp) y₂ (lowMask K c)
  obtain ⟨z₂, e₂, h₂, v₂⟩ := (hw z₁).and v₁
  obtain ⟨z₃, e₃, h₃, v₃⟩ := run_const (inp := dinp) z₂ 1
  obtain ⟨z₄, e₄, h₄, v₄⟩ := (hv z₃).and v₃
  obtain ⟨z₅, e₅, h₅, v₅⟩ := v₄.shl c
  have s₅ := (h₃.trans h₄).trans h₅
  obtain ⟨z₆, e₆, h₆, v₆⟩ := v₅.xor (v₂.mono s₅)
  have s₆ := s₅.trans h₆
  obtain ⟨ts, z₇, e₇, h₇, v₇⟩ := run_debraizeTable (v₂.mono s₆) ((v₄.mono h₅).mono h₆) v₆
  obtain ⟨z₈, e₈, h₈, v₈⟩ := run_const (inp := dinp) z₇ 0
  have s₈ := (s₆.trans h₇).trans h₈
  obtain ⟨rr, z₉, e₉, h₉, _, v₉⟩ := run_tabRep (P := fun _ => True) c n
    (fun _ _ => trivial) (v₂.mono s₈) v₈ fun _ => ⟨trivial, trivial⟩
  obtain ⟨z₁₀, e₁₀, h₁₀, v₁₀⟩ := (ha z₉).sub v₉
  have s₁₀ := h₉.trans h₁₀
  have t₁₀ := ((((h₅.trans h₆).trans h₇).trans h₈).trans s₁₀)
  have s := ((((k₁.trans k₂).trans h₁).trans h₂).trans s₈).trans s₁₀
  refine ⟨_, rr, ts, (_, ⟨_, 1, _⟩), z₁₀, ⟨?_, s.rand, s.ok, ((v₁.mono h₂).mono s₈).mono s₁₀,
    (v₇.mono h₈).mono s₁₀, v₉.mono h₁₀, v₄.mono t₁₀, v₁₀, hb z₁₀, v₈.mono s₁₀⟩, fun r e => ?_⟩
  · have e := s.size
    rw [show (BuildState.empty (tableSignature K (c + 1)) (1 * 2 + 2)).size = 0 from rfl] at e
    omega
  · exact bind_eq f₁ <| bind_eq f₂ <| bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <|
      bind_eq e₅ <| bind_eq e₆ <| bind_eq e₇ <| bind_eq e₈ <| bind_eq e₉ <| bind_eq e₁₀ e

/-- The program for two or more chunks: one wire has the value `secondAddress`. -/
theorem run_debraizeBody (c k : ℕ) :
    ∃ o al z, (debraizeA2BBody c (k + 2)).run' = ([[o, 1]], z) ∧
      Has dinp z al (fun p => secondAddress c (k + 2) (p.1 0 0) (p.1 0 1) (p.2 0)) := by
  obtain ⟨μ, rr, ts, q, z₀, h, run⟩ := run_debraizeStart c (k + 2)
  obtain ⟨q₁, _, z₁, e₁, h₁, _, hβ, hA, hR, hB⟩ :=
    run_debraizeStep (k + 2) 0 h.μ h.table h.β h.A h.R h.B
  obtain ⟨q₂, al, z₂, e₂, h₂, hal, hβ, hA, hR, hB⟩ :=
    run_debraizeStep (k + 1) 1 (h.μ.mono h₁) (h.table.mono h₁) hβ hA hR hB
  obtain ⟨q₃, z₃, _, e₃, h₃, hB⟩ :=
    run_debraizeLoop k 2 ((h.μ.mono h₁).mono h₂) ((h.table.mono h₁).mono h₂) hβ hA hR hB
  obtain ⟨z₄, e₄, h₄, _⟩ := hB.xor (((h.rr.mono h₁).mono h₂).mono h₃)
  exact ⟨1 * 2 + 2 + z₃.size, al, z₄,
    run _ (bind_eq (bind_eq e₁ <| bind_eq e₂ e₃) <| bind_eq e₄ rfl), (hal.mono h₃).mono h₄⟩

/-- For the secret zero, the address of the second lookup without the carry can be zero. An example
is: both shares are zero, and the random word is zero. -/
theorem secondAddress_zero (c n : ℕ) : secondAddress c n 0 0 0 = 0 := by
  have h : rep c (low c (0 : BitVec (c * n))) n = 0 := by
    rw [Chunk.rep_eq_mul]
    simp
  rw [secondAddress, h]
  simp

/-- The second chunk of a word that is a sum of a shifted word and of one chunk. -/
private theorem second_chunk {K c m : ℕ} (hm : c ≤ m) (hK : c + m = K) {p : BitVec K}
    (hp : low c p = p) (E y : BitVec K) :
    low c (low m (low K (p + E <<< c) >>> c + low c y)) = low c (E + y) := by
  rw [Chunk.low_low hm, Chunk.add_shl_eq_xor hp, Chunk.join_shr le_rfl hp,
    show K - c = m by omega, BitVec.add_comm, Chunk.low_add_left, BitVec.add_comm,
    ← Chunk.low_low hm, Chunk.low_add_left, Chunk.low_low hm]

/-- The negative of a chunk that is not zero: the sum of the chunk and of its negative is
`2 ^ c`. -/
private theorem add_low_neg {K c : ℕ} (hK : c ≤ K) {r : BitVec K} (hr : low c r = r) (h : r ≠ 0) :
    r + low c (-r) = (1 : BitVec K) <<< c := by
  have h1 : r.toNat < 2 ^ c := by
    rw [← hr, Chunk.toNat_low]
    exact Nat.mod_lt _ (Nat.two_pow_pos c)
  have h0 : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  have hd : 2 ^ (c + d) = 2 ^ c + 2 ^ c * (2 ^ d - 1) := by
    have := Nat.two_pow_pos d
    rw [Nat.pow_add, Nat.add_comm (2 ^ c), ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel this]
  have e : (2 ^ (c + d) - r.toNat) % 2 ^ (c + d) % 2 ^ c = 2 ^ c - r.toNat := by
    rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (Nat.pos_of_ne_zero h0)), hd,
      show 2 ^ c + 2 ^ c * (2 ^ d - 1) - r.toNat =
        (2 ^ c - r.toNat) + 2 ^ c * (2 ^ d - 1) by omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, Chunk.toNat_low, BitVec.toNat_neg, e, Nat.add_sub_of_le h1.le,
    BitVec.shiftLeft_eq_mul_twoPow, one_mul, BitVec.toNat_twoPow]

/-- For the secret `2 ^ c`, the address of the second lookup without the carry is never zero. -/
theorem secondAddress_ne_zero (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) (a b w : BitVec (c * n))
    (h : a + b = (1 : BitVec (c * n)) <<< c) : secondAddress c n a b w ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : c ≤ c * (k + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos k)
  have hK : c + c * (k + 1) = c * (k + 2) := by ring
  let r := low c w
  let q := rep c r (k + 1)
  have hr : low c r = r := Chunk.low_low le_rfl w
  have hb := Chunk.split c b
  have hs : rep c r (k + 2) = q <<< c + r := Chunk.rep_succ c r (k + 1)
  change low c (low (c * (k + 1)) (low (c * (k + 2)) (a - rep c r (k + 2) + low c b) >>> c +
    low c (b >>> c))) ≠ 0
  by_cases h0 : r = 0
  · have hq : q = 0 := by
      change rep c r (k + 1) = 0
      rw [Chunk.rep_eq_mul, h0]
      simp
    have e : a - rep c r (k + 2) + low c b = 0 + (1 - b >>> c) <<< c := by
      rw [hs, hq, h0]
      simp only [BitVec.shiftLeft_eq_mul_twoPow] at h hb ⊢
      linear_combination h + hb
    rw [e, second_chunk hm hK (by simp), show 1 - b >>> c + b >>> c = 1 by ring]
    intro h1
    have h1 := congrArg (fun v => v.getLsbD 0) h1
    have : 0 < c * (k + 2) := Nat.mul_pos hc (Nat.succ_pos _)
    simp only [Chunk.getLsbD_low] at h1
    simp [this, show 0 < c by omega] at h1
  · have hneg := add_low_neg (by omega) hr h0
    have e : a - rep c r (k + 2) + low c b = low c (-r) + (-(b >>> c) - q) <<< c := by
      rw [hs]
      simp only [BitVec.shiftLeft_eq_mul_twoPow] at h hb hneg ⊢
      linear_combination h + hb - hneg
    rw [e, second_chunk hm hK (Chunk.low_low le_rfl _), show -(b >>> c) - q + b >>> c = -q by ring,
      ← Chunk.low_neg]
    have hq : low c q = r := by
      change low c (rep c r (k + 1)) = r
      rw [Chunk.rep_succ, BitVec.add_comm, Chunk.low_add_shl, hr]
    rw [hq]
    intro h1
    have hneg : r = 0 + (1 : BitVec (c * (k + 2))) <<< c := by
      rw [h1] at hneg
      linear_combination hneg
    have h2 := congrArg (low c) hneg
    rw [hr, Chunk.low_add_shl] at h2
    exact h0 (h2.trans (by simp))

end Tab

/-! ### The negative result -/

/-- Two functions with the same distribution have the same values. -/
private theorem exists_of_sameDist {R R' Ω : Type*} [Fintype R] [Fintype R'] [Nonempty R']
    [DecidableEq Ω] {f : R → Ω} {g : R' → Ω} (h : SameDist f g) (r : R) : ∃ r', g r' = f r := by
  by_contra hc
  have h0 : count g (f r) = 0 := (count_eq_zero_iff g (f r)).mpr fun r' e => hc ⟨r', e⟩
  have h1 := h (f r)
  rw [h0, Nat.zero_mul] at h1
  rcases Nat.mul_eq_zero.mp h1 with h1 | h1
  · exact (count_eq_zero_iff f (f r)).mp h1 r rfl
  · exact Fintype.card_ne_zero h1

/-- A circuit with two random words is not first-order probing secure when one wire has the value
zero for the secret zero, and never has this value for a second secret `s`. -/
private theorem not_isProbingSecure_of_wire {K d : ℕ}
    (body : BuildM (tableSignature K d) (1 * 2 + 2) (List (List WireId)))
    {ys : List (List WireId)} {z : Tab.State K d (1 * 2 + 2)} (e : body.run' = (ys, z))
    {i : WireId} {f : BitVec K → BitVec K → BitVec K → BitVec K}
    (hi : Tab.Has Tab.dinp z i (fun p => f (p.1 0 0) (p.1 0 1) (p.2 0))) (s : BitVec K)
    (h0 : f 0 0 0 = 0) (hs : ∀ a b w, a + b = s → f a b w ≠ 0) :
    ¬ IsProbingSecure ((MaskedCircuit.build 1 2 2 1 2 body).toGadget (tableInterp K d))
      (addEncoding 2 (BitVec K)) 1 := by
  intro h
  let G := (MaskedCircuit.build 1 2 2 1 2 body).toGadget (tableInterp K d)
  obtain ⟨W, hv⟩ : ∃ W, ∀ (x : Fin 1 → Fin 2 → BitVec K) (ρ : Fin 2 → BitVec K),
      G.wire W x ρ = f (x 0 0) (x 0 1) (ρ 0) :=
    ⟨resolve (1 * 2 + 2) body.run'.2.size i, fun x ρ =>
      (Tab.wire_val (o := 2) body x ρ i).trans (by rw [e]; exact hi.val (x, ρ))⟩
  have : Nonempty ((Fin 1 → (addEncoding 2 (BitVec K)).Sharing s) ×
      (Fin (MaskedCircuit.build 1 2 2 1 2 body).randCount → BitVec K)) :=
    have S : (addEncoding 2 (BitVec K)).Sharing s :=
      ⟨![s, 0], by simp [addEncoding, Fin.sum_univ_two]⟩
    ⟨(fun _ => S, fun _ => 0)⟩
  have hd := h {W} (Finset.card_singleton W).le (fun _ => 0) (fun _ => s)
  obtain ⟨p, hp⟩ := exists_of_sameDist hd
    (fun _ => ⟨fun _ => 0, by simp [addEncoding]⟩, fun _ => 0)
  have hp : G.wire W (fun i => (p.1 i).1) p.2 = G.wire W (fun _ _ => 0) (fun _ => 0) :=
    congrFun hp ⟨W, Finset.mem_singleton_self _⟩
  refine hs _ _ _ ?_ (((hv _ _).symm.trans hp).trans ((hv _ _).trans h0))
  simpa [addEncoding, Fin.sum_univ_two] using (p.1 0).2

/-- **The "new method" of Debraize is not first-order probing secure**, for each chunk size `c ≥ 1`
and for each number `n ≥ 2` of chunks.

The statement is that some set with at most one probe has different distributions for two secrets.
The proof uses one probe on the wire with the address of the second lookup without the carry, and
the secrets `0` and `2 ^ c`. -/
theorem debraizeA2B_not_isProbingSecure (c n : ℕ) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    ¬ IsProbingSecure ((debraizeA2B c n).toGadget (tableInterp (c * n) (c + 1)))
      (addEncoding 2 (BitVec (c * n))) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨o, al, z, e, hal⟩ := Tab.run_debraizeBody c k
  exact not_isProbingSecure_of_wire (debraizeA2BBody c (k + 2)) e hal ((1 : BitVec _) <<< c)
    (Tab.secondAddress_zero c (k + 2))
    fun a b w => Tab.secondAddress_ne_zero c (k + 2) hc hn a b w

end Masking
