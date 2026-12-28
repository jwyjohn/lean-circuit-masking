/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Safe

/-!
# The steps of the one-table version of the method of Coron and Tchulkine

The file `Masking.Gadgets.TableA2B.Circuit` gives the exact version and its source.
This file runs the parts of the program `Masking.ctA2BBody`. For each part it gives the values of
the results, the number of gates, and the proof that all new wires are safe.

The secret is `x`, the arithmetic mask is `b`, and the random word is `w = γ ‖ r`. The loop
invariant before the step `i`, with `m` chunks that remain, is `Masking.Tab.CtInv`:

* `A = (x ≫ c * i) - (b ≫ c * i) - w * S` modulo `2 ^ (c * m)`. The word `S` has a one in the last
  position of each chunk.
* `R = b ≫ c * i`.
* `B` has the last `c * i` bits of `x ⊕ b ⊕ (r ‖ … ‖ r)`.
-/

@[expose] public section

namespace Masking.Tab

open Cslib.Circuits
open BuildM (bind_eq)
open Chunk (low rep)

variable {c n : ℕ}

/-- The state of the builder for `n` chunks with `c` bits. -/
abbrev CtState (c n : ℕ) := State (c * n) c (1 * 2 + 1)

/-- The word `x ⊕ (r ‖ … ‖ r) ⊕ b`. The loop collects its chunks. -/
def masked (c n : ℕ) (p : Smp (c * n)) : BitVec (c * n) :=
  p.1 ^^^ rep c (low c p.2.2) n ^^^ p.2.1

/-- The content of the table: `(j + w) ⊕ r`. -/
def entryVal (c n : ℕ) (j : ℕ) (p : Smp (c * n)) : BitVec (c * n) :=
  (BitVec.ofNat (c * n) j + p.2.2) ^^^ low c p.2.2

/-- The loop invariant before the step `i`, with `m` chunks that remain. -/
structure CtInv (z : CtState c n) (q : TabState) (m i : ℕ) : Prop where
  A : Has inp z q.A fun p =>
    low (c * m) (p.1 >>> (c * i) - p.2.1 >>> (c * i) - p.2.2 * rep c 1 n)
  R : Has inp z q.R fun p => p.2.1 >>> (c * i)
  B : Has inp z q.B fun p => low (c * i) (masked c n p)

/-- An extension of the program keeps the loop invariant. -/
theorem CtInv.mono {z z' : CtState c n} {g r : ℕ} (h : Step z z' g r) {q : TabState} {m i : ℕ}
    (hq : CtInv z q m i) : CtInv z' q m i := ⟨hq.A.mono h, hq.R.mono h, hq.B.mono h⟩

private theorem ofNat_low_mod {K : ℕ} (c : ℕ) (v : BitVec K) :
    BitVec.ofNat K ((low c v).toNat % 2 ^ c) = low c v := by
  apply BitVec.eq_of_toNat_eq
  rw [Chunk.toNat_low, Nat.mod_mod, ← Chunk.toNat_low, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Build the table. -/
theorem run_ctTable {z : CtState c n} (hz : Good inp Safe z) {w r : WireId}
    (hw : Has inp z w fun p => p.2.2) (hr : Has inp z r fun p => low c p.2.2) :
    ∃ ts z', (List.range (2 ^ c)).mapM (ctEntry w r) z = (ts, z') ∧ Step z z' (3 * 2 ^ c) 0 ∧
      Good inp Safe z' ∧ HasTable inp z' ts (entryVal c n) := by
  obtain ⟨ts, z', e, h, g, hl, hv⟩ := run_table (T := entryVal c n) (g := 3)
    (entry := ctEntry w r) (List.range (2 ^ c)) hz (by
      intro u l hu gu j
      obtain ⟨z₁, e₁, h₁, v₁⟩ := run_const (inp := inp) u (BitVec.ofNat (c * n) j)
      have g₁ := gu.step h₁ (.free (fun _ _ => _) fun _ => rfl) v₁
      obtain ⟨z₂, e₂, h₂, v₂⟩ := v₁.add ((hw.mono hu).mono h₁)
      have g₂ := g₁.step h₂ (.free (fun _ w => BitVec.ofNat (c * n) j + w) fun _ => rfl) v₂
      obtain ⟨z₃, e₃, h₃, v₃⟩ := v₂.xor (((hr.mono hu).mono h₁).mono h₂)
      have g₃ := g₂.step h₃
        (.free (fun _ w => (BitVec.ofNat (c * n) j + w) ^^^ low c w) fun _ => rfl) v₃
      exact ⟨_, z₃, bind_eq e₁ <| bind_eq e₂ e₃, (h₁.trans h₂).trans h₃, g₃, v₃⟩)
  rw [List.length_range] at hl h
  refine ⟨ts, z', e, h.cast (Nat.mul_comm _ _) rfl, g, hl, fun j hj => ?_⟩
  have := hv j hj (by rw [List.length_range, ← hl]; exact hj)
  rwa [List.getElem_range] at this

/-! ### The words of one step -/

/-- The sum of the word `A` and of the last chunk of the mask in the step `i`, with `m + 1` chunks
that remain. -/
def wordA (c n m i : ℕ) (p : Smp (c * n)) : BitVec (c * n) :=
  low (c * (m + 1))
    (p.1 >>> (c * i) - (p.2.1 >>> (c * (i + 1))) <<< c - p.2.2 * rep c 1 n)

/-- The table entry that the step `i` reads. -/
def wordT (c n i : ℕ) (p : Smp (c * n)) : BitVec (c * n) :=
  (low c (p.1 >>> (c * i) - p.2.2) + p.2.2) ^^^ low c p.2.2

/-- The word that the arithmetic mask hides in the step `i`. -/
def wordY (c n i : ℕ) (x w : BitVec (c * n)) : BitVec (c * n) :=
  ((x >>> (c * i) - w * rep c 1 n) >>> c) <<< (c * (i + 1))

/-- The chunks of `wordA` above the last one, as a function of the masked word `b`. -/
def wordH (c n m i : ℕ) (b : BitVec (c * n)) : BitVec (c * n) :=
  low (c * (m + 1)) ((-(b >>> (c * (i + 1)))) <<< c)

section Words

variable {m i : ℕ}

/-- A second form of `wordA`: the random word masks the secret. -/
theorem wordA_eq (m i : ℕ) (p : Smp (c * n)) : wordA c n m i p =
    low (c * (m + 1)) ((p.1 >>> (c * i) - p.2.2 * rep c 1 n) -
      (p.2.1 >>> (c * (i + 1))) <<< c) := by
  rw [wordA, sub_right_comm]

/-- A shift by `i` chunks and then by one chunk. -/
theorem shift_succ (c i : ℕ) (v : BitVec (c * n)) :
    (v >>> (c * i)) >>> c = v >>> (c * (i + 1)) := by
  rw [Nat.mul_succ, BitVec.shiftRight_add]

private theorem le_chunk (c m : ℕ) : c ≤ c * (m + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos m)

/-- The address of the table: subtract the low chunk of `w` from the chunk `i` of `x`, modulo
`2 ^ c`. This is not the chunk `i` of the difference `x - w`. -/
theorem low_wordA (m i : ℕ) (p : Smp (c * n)) :
    low c (wordA c n m i p) = low c (p.1 >>> (c * i) - p.2.2) :=
  Chunk.addr_eq (Chunk.rep_one_eq c n) (le_chunk c m) _ _ _

/-- The arithmetic mask `b` hides the chunks above the last one. -/
theorem high_wordA (hn : m + 1 + i = n) (p : Smp (c * n)) :
    wordA c n m i p ^^^ low c (wordA c n m i p) =
      wordH c n m i (p.2.1 - wordY c n i p.1 p.2.2) := by
  rw [wordA_eq]
  refine Chunk.high_eq (le_chunk c m) ?_ _ _
  rw [← hn, show m + 1 + i = m + (i + 1) by omega, Nat.mul_add c m (i + 1), Nat.add_sub_cancel]
  exact Nat.le_refl _

private theorem low_pair (c : ℕ) (u v : BitVec (c * n)) :
    low c (low c u ^^^ low c v) = low c u ^^^ low c v := by
  rw [Chunk.low_xor, Chunk.low_low le_rfl, Chunk.low_low le_rfl]

/-- The word after the addition of the table entry. -/
theorem converted_eq (m i : ℕ) (p : Smp (c * n)) :
    low (c * (m + 1)) ((wordA c n m i p ^^^ low c (wordA c n m i p)) + wordT c n i p) =
      low (c * (m + 1)) ((low c (p.1 >>> (c * i)) ^^^ low c p.2.2) ^^^
        (p.1 >>> (c * i) >>> c - p.2.1 >>> (c * (i + 1)) - p.2.2 * rep c 1 n) <<< c) := by
  rw [wordT, ← low_wordA m, Chunk.add_entry_eq]
  exact Chunk.next_eq (Chunk.rep_one_eq c n) _ _ _ _

/-- The last chunk of this word is the chunk of the secret with the mask `r`. -/
theorem converted_low (m i : ℕ) (p : Smp (c * n)) :
    low c (low (c * (m + 1)) ((wordA c n m i p ^^^ low c (wordA c n m i p)) + wordT c n i p)) =
      low c (p.1 >>> (c * i)) ^^^ low c p.2.2 := by
  rw [converted_eq]
  exact Chunk.join_low (le_chunk c m) (low_pair c _ _) _

/-- The other chunks of this word are the word `A` of the next step. -/
theorem converted_shr (hn : m + 1 + i = n) (p : Smp (c * n)) :
    low (c * (m + 1)) ((wordA c n m i p ^^^ low c (wordA c n m i p)) + wordT c n i p) >>> c =
      low (c * m) (p.1 >>> (c * (i + 1)) - p.2.1 >>> (c * (i + 1)) - p.2.2 * rep c 1 n) := by
  rw [converted_eq, Chunk.join_shr (Nat.mul_le_mul_left c (by omega)) (low_pair c _ _),
    Nat.mul_succ, Nat.add_sub_cancel, shift_succ]

/-- The converted chunk with the mask of the result. -/
theorem collected_eq (hn : m + 1 + i = n) (p : Smp (c * n)) :
    (low c (p.1 >>> (c * i)) ^^^ low c p.2.2) ^^^ low c (p.2.1 >>> (c * i)) =
      low c (masked c n p >>> (c * i)) := by
  rw [masked, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, Chunk.low_xor,
    Chunk.low_xor, Chunk.low_rep_shr c n i (by omega) (Chunk.low_low le_rfl _)]

/-- A function of the table entry and of the masked word `b` is safe. -/
theorem safe_wordH (hn : m + 1 + i = n) (F : BitVec (c * n) → BitVec (c * n) → BitVec (c * n)) :
    Safe fun p => F (wordA c n m i p ^^^ low c (wordA c n m i p)) (wordT c n i p) :=
  .entry c (fun b t => F (wordH c n m i b) t) (fun x => x >>> (c * i)) (wordY c n i) fun p =>
    congrArg (F · (wordT c n i p)) (high_wordA hn p)

/-- A function of the masked result is safe. -/
theorem safe_masked (F : BitVec (c * n) → BitVec (c * n)) : Safe fun p => F (masked c n p) :=
  .boolean (fun u _ => F u) (fun x w => x ^^^ rep c (low c w) n) fun _ => rfl

end Words

/-! ### The gates of one step -/

/-- The results of the first part of a step. -/
structure CtAddressVal (z : CtState c n) (u : CtAddress) (m i : ℕ) : Prop where
  rl : Has inp z u.rl fun p => low c (p.2.1 >>> (c * i))
  tm : Has inp z u.tm fun _ => lowMask (c * n) (c * (m + 1))
  a : Has inp z u.a (wordA c n m i)
  al : Has inp z u.al fun p => low c (wordA c n m i p)

/-- Run the first part of a step. All new wires are safe. -/
theorem run_ctAddress {m i : ℕ} {z : CtState c n} (hz : Good inp Safe z)
    {μ : WireId} {q : TabState} (hμ : Has inp z μ fun _ => lowMask (c * n) c)
    (hq : CtInv z q (m + 1) i) :
    ∃ u z', ctAddress c μ (m + 1) q z = (u, z') ∧ Step z z' 5 0 ∧ Good inp Safe z' ∧
      CtAddressVal z' u m i := by
  have hS := Chunk.rep_one_eq c n
  obtain ⟨z₁, e₁, h₁, v₁⟩ := hq.R.and hμ
  have g₁ := hz.step h₁ (.free (fun b _ => low c (b >>> (c * i))) fun _ => rfl) v₁
  obtain ⟨z₂, e₂, h₂, v₂⟩ := (hq.A.mono h₁).add v₁
  have g₂ := g₁.step h₂ (.arith hS (fun b u =>
    low (c * (m + 1)) (u - b >>> (c * i)) + low c (b >>> (c * i))) (fun x => x >>> (c * i))
      fun p => by rw [sub_right_comm (p.1 >>> (c * i))]) v₂
  obtain ⟨z₃, e₃, h₃, v₃⟩ := run_const (inp := inp) z₂ (lowMask (c * n) (c * (m + 1)))
  have g₃ := g₂.step h₃ (.free (fun _ _ => lowMask (c * n) (c * (m + 1))) fun _ => rfl) v₃
  obtain ⟨z₄, e₄, h₄, v₄⟩ := (v₂.mono h₃).and v₃
  replace v₄ : Has inp z₄ _ (wordA c n m i) := v₄.congr fun p =>
    (Chunk.sum_eq _ _ _ _ _).trans (by rw [shift_succ, wordA])
  have g₄ := g₃.step h₄ (.arith hS (fun b u =>
    low (c * (m + 1)) (u - (b >>> (c * (i + 1))) <<< c)) (fun x => x >>> (c * i))
      (wordA_eq m i)) v₄
  have h₂₄ := (h₂.trans h₃).trans h₄
  obtain ⟨z₅, e₅, h₅, v₅⟩ := v₄.and ((hμ.mono h₁).mono h₂₄)
  have g₅ := g₄.step h₅ (.arith hS (fun b u =>
    low c (low (c * (m + 1)) (u - (b >>> (c * (i + 1))) <<< c))) (fun x => x >>> (c * i))
      fun p => congrArg (low c) (wordA_eq m i p)) v₅
  exact ⟨⟨_, _, _, _⟩, z₅,
    bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ rfl,
    (h₁.trans h₂₄).trans h₅, g₅, (v₁.mono h₂₄).mono h₅, (v₃.mono h₄).mono h₅, v₄.mono h₅, v₅⟩

/-- Run the second part of a step. All new wires are safe. -/
theorem run_ctConvert {m i : ℕ} (hn : m + 1 + i = n) {z : CtState c n} (hz : Good inp Safe z)
    {μ : WireId} {ts : List WireId} {u : CtAddress}
    (hμ : Has inp z μ fun _ => lowMask (c * n) c) (ht : HasTable inp z ts (entryVal c n))
    (hu : CtAddressVal z u m i) :
    ∃ v z', ctConvert μ ts u z = (v, z') ∧ Step z z' 5 0 ∧ Good inp Safe z' ∧
      Has inp z' v.1 (fun p => low (c * (m + 1))
        ((wordA c n m i p ^^^ low c (wordA c n m i p)) + wordT c n i p)) ∧
      Has inp z' v.2 (fun p => low c (p.1 >>> (c * i)) ^^^ low c p.2.2) := by
  obtain ⟨z₁, e₁, h₁, v₁⟩ := ht.lookup hu.al
  replace v₁ : Has inp z₁ _ (wordT c n i) := v₁.congr fun p => by
    rw [entryVal, ofNat_low_mod, low_wordA, wordT]
  have g₁ := hz.step h₁ (safe_wordH hn fun _ t => t) v₁
  obtain ⟨z₂, e₂, h₂, v₂⟩ := (hu.a.mono h₁).xor (hu.al.mono h₁)
  have g₂ := g₁.step h₂ (safe_wordH hn fun b _ => b) v₂
  obtain ⟨z₃, e₃, h₃, v₃⟩ := v₂.add (v₁.mono h₂)
  have g₃ := g₂.step h₃ (safe_wordH hn fun b t => b + t) v₃
  have h₁₃ := (h₁.trans h₂).trans h₃
  obtain ⟨z₄, e₄, h₄, v₄⟩ := v₃.and (hu.tm.mono h₁₃)
  have g₄ := g₃.step h₄ (safe_wordH hn fun b t => low (c * (m + 1)) (b + t)) v₄
  obtain ⟨z₅, e₅, h₅, v₅⟩ := v₄.and ((hμ.mono h₁₃).mono h₄)
  have g₅ := g₄.step h₅ (safe_wordH hn fun b t => low c (low (c * (m + 1)) (b + t))) v₅
  exact ⟨(_, _), z₅, bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ rfl,
    (h₁₃.trans h₄).trans h₅, g₅, v₄.mono h₅, v₅.congr (converted_low m i)⟩

/-- Run the last part of a step. All new wires are safe. -/
theorem run_ctCollect {m i : ℕ} (hn : m + 1 + i = n) {z : CtState c n} (hz : Good inp Safe z)
    {q : TabState} (hq : CtInv z q (m + 1) i) {rl h hl : WireId}
    (hrl : Has inp z rl fun p => low c (p.2.1 >>> (c * i)))
    (hh : Has inp z h fun p => low (c * (m + 1))
      ((wordA c n m i p ^^^ low c (wordA c n m i p)) + wordT c n i p))
    (hhl : Has inp z hl fun p => low c (p.1 >>> (c * i)) ^^^ low c p.2.2) :
    ∃ q' z', ctCollect c i q rl h hl z = (q', z') ∧ Step z z' 5 0 ∧ Good inp Safe z' ∧
      CtInv z' q' m (i + 1) := by
  obtain ⟨z₁, e₁, h₁, v₁⟩ := hhl.xor hrl
  replace v₁ := v₁.congr (collected_eq hn)
  have g₁ := hz.step h₁ (safe_masked fun u => low c (u >>> (c * i))) v₁
  obtain ⟨z₂, e₂, h₂, v₂⟩ := v₁.shl (c * i)
  have g₂ := g₁.step h₂ (safe_masked fun u => low c (u >>> (c * i)) <<< (c * i)) v₂
  obtain ⟨z₃, e₃, h₃, v₃⟩ := ((hq.B.mono h₁).mono h₂).xor v₂
  replace v₃ := v₃.congr fun p => Chunk.collect_eq (m := i) (c := c) (masked c n p)
  have g₃ := g₂.step h₃ (safe_masked fun u => low (c * (i + 1)) u) v₃
  have h₁₃ := (h₁.trans h₂).trans h₃
  obtain ⟨z₄, e₄, h₄, v₄⟩ := (hh.mono h₁₃).shr c
  have g₄ := g₃.step h₄ (safe_wordH hn fun b t => low (c * (m + 1)) (b + t) >>> c) v₄
  replace v₄ := v₄.congr (converted_shr hn)
  obtain ⟨z₅, e₅, h₅, v₅⟩ := ((hq.R.mono h₁₃).mono h₄).shr c
  replace v₅ := v₅.congr fun p => shift_succ c i p.2.1
  have g₅ := g₄.step h₅ (.free (fun b _ => b >>> (c * (i + 1))) fun _ => rfl) v₅
  exact ⟨⟨_, _, _⟩, z₅, bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ rfl,
    (h₁₃.trans h₄).trans h₅, g₅, v₄.mono h₅, v₅, (v₃.mono h₄).mono h₅⟩

/-- One step of the loop keeps the invariant. All new wires are safe. -/
theorem run_ctStep {m i : ℕ} (hn : m + 1 + i = n) {z : CtState c n} (hz : Good inp Safe z)
    {μ : WireId} {ts : List WireId} {q : TabState}
    (hμ : Has inp z μ fun _ => lowMask (c * n) c) (ht : HasTable inp z ts (entryVal c n))
    (hq : CtInv z q (m + 1) i) :
    ∃ q' z', ctStep c μ ts (m + 1) i q z = (q', z') ∧ Step z z' 15 0 ∧ Good inp Safe z' ∧
      CtInv z' q' m (i + 1) := by
  obtain ⟨u, z₁, e₁, h₁, g₁, hu⟩ := run_ctAddress hz hμ hq
  obtain ⟨v, z₂, e₂, h₂, g₂, hh, hl⟩ := run_ctConvert hn g₁ (hμ.mono h₁) (ht.mono h₁) hu
  obtain ⟨q', z₃, e₃, h₃, g₃, hq'⟩ :=
    run_ctCollect hn g₂ ((hq.mono h₁).mono h₂) (hu.rl.mono h₂) hh hl
  exact ⟨q', z₃, bind_eq e₁ <| bind_eq e₂ e₃, (h₁.trans h₂).trans h₃, g₃, hq'⟩

/-- The loop converts all chunks. All new wires are safe. -/
theorem run_ctLoop {μ : WireId} {ts : List WireId} (m i : ℕ) (hn : m + i = n) {z : CtState c n}
    (hz : Good inp Safe z) {q : TabState} (hμ : Has inp z μ fun _ => lowMask (c * n) c)
    (ht : HasTable inp z ts (entryVal c n)) (hq : CtInv z q m i) :
    ∃ q' z', ctLoop c μ ts m i q z = (q', z') ∧ Step z z' (15 * m) 0 ∧ Good inp Safe z' ∧
      CtInv z' q' 0 n := by
  induction m generalizing i z q with
  | zero =>
    rw [Nat.zero_add] at hn
    exact ⟨q, z, rfl, .refl z, hz, hn ▸ hq⟩
  | succ m ih =>
    obtain ⟨q₁, z₁, e₁, h₁, g₁, i₁⟩ := run_ctStep hn hz hμ ht hq
    obtain ⟨q₂, z₂, e₂, h₂, g₂, i₂⟩ := ih (i + 1) (by omega) g₁ (hμ.mono h₁) (ht.mono h₁) i₁
    exact ⟨q₂, z₂, bind_eq e₁ e₂, (h₁.trans h₂).cast (by omega) rfl, g₂, i₂⟩

end Masking.Tab
