/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin
public import Masking.Gadgets.BCZSimulation
public import Masking.Gadgets.Linear
public import Masking.Complexity.Asymptotics
public import Masking.Complexity.Recurrence

/-!
# High-order conversion from Boolean masking to arithmetic masking

This file gives numerical cost recurrences for Coron (CHES 2017) and Bettale, Coron
and Zeitoun (TCHES 2018). It implements the latter conversion as a circuit.
The circuit's gate count and declared number of random words are independent of the
word size `k`. These measures count word operations and words.

## The algorithm of Bettale, Coron and Zeitoun

The function `C n` has `n + 1` Boolean shares as input and `n` arithmetic shares as output.

* `C 1 (x₁, x₂) = x₁ ⊕ x₂`.
* For `n ≥ 2`: refresh the input to get `y₁, …, y_{n+1}` (the first share collects the random
  values). Let `z₁ = Ψ(y₁, y₂)` for an odd `n` and `z₁ = y₁ ⊕ Ψ(y₁, y₂)` for an even `n`.
  Let `z_i = Ψ(y₁, y_{i+1})` for `2 ≤ i ≤ n`. Let `A = C (n-1) (y₂, …, y_{n+1})` and
  `B = C (n-1) (z₁, …, z_n)`. The result is `D_i = A_i + B_i` for `i ≤ n - 2`,
  `D_{n-1} = A_{n-1}` and `D_n = B_{n-1}`.

The conversion of `n` shares calls `C n (x₁, …, x_n, 0)`. Build and size include
zero shares, with one constant gate. Correctness and SNI at order `n - 1` assume
at least one share.

## Main definitions

* `Masking.bczOps`, `Masking.bczRand`: the cost recurrences of Bettale, Coron and Zeitoun.
* `Masking.coronOps`, `Masking.coronRand`: numerical recurrences for comparison.
* `Masking.bczCM`: the function `C n` as a program.
* `Masking.bczB2A n k`: the conversion circuit for `n` shares on `k`-bit words.
* `Masking.bczGates`: the gate count of `Masking.bczCM` in the gate basis of this library.

## Implementation notes

The BCZ recurrences start at one share and the Coron recurrences at two. Earlier
arguments have value zero. The closed forms concern the defined sequences.
The correspondence of `coronRand` with the paper's random draws remains unverified.

The recursive program `C n` has `bczGates n` gates, at most `bczOps n`.
The circuit adds one constant gate. At one share it has two gates and `bczOps 1 = 1`.
The circuit declares `bczRand n` random inputs.

## References

* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to
  Arithmetic Masking*, TCHES 2018.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Numerical cost recurrences -/

/-- The number of operations of `C n` in Bettale, Coron and Zeitoun:
`T 1 = 1` and `T n = 2 * T (n - 1) + 6 * n + 1`. -/
def bczOps : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * bczOps (n + 1) + 6 * (n + 2) + 1

/-- The number of random values of `C n` in Bettale, Coron and Zeitoun:
`R 1 = 0` and `R n = 2 * R (n - 1) + n`. -/
def bczRand : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 2 * bczRand (n + 1) + (n + 2)

/-- Coron operation recurrence with `T 2 = 11` and `T n = 2 * T (n - 1) + 12 * n - 3` for `n ≥ 3`. -/
def coronOps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 11
  | n + 3 => 2 * coronOps (n + 2) + 12 * (n + 3) - 3

/-- Assumed Coron randomness recurrence with `R 2 = 2` and
`R n = 2 * R (n - 1) + 3 * n - 2` for `n ≥ 3`. -/
def coronRand : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | n + 3 => 2 * coronRand (n + 2) + 3 * (n + 3) - 2

/-- The closed form `T n = 10 * 2 ^ n - 6 * n - 13`. -/
theorem bczOps_closed (n : ℕ) (hn : 1 ≤ n) : bczOps n + 6 * n + 13 = 10 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bczOps, pow_succ]
    omega

/-- The closed form `R n = 3 * 2 ^ (n - 1) - n - 2`. -/
theorem bczRand_closed (n : ℕ) (hn : 1 ≤ n) : bczRand n + n + 2 = 3 * 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bczRand, Nat.add_sub_cancel, pow_succ]
    rw [Nat.add_sub_cancel] at ih
    omega

/-- The closed form `T n = 14 * 2 ^ n - 12 * n - 21`. -/
theorem coronOps_closed (n : ℕ) (hn : 2 ≤ n) : coronOps n + 12 * n + 21 = 14 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coronOps, pow_succ]
    omega

/-- The closed form `R n = 3 * 2 ^ n - 3 * n - 4`. -/
theorem coronRand_closed (n : ℕ) (hn : 2 ≤ n) : coronRand n + 3 * n + 4 = 3 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coronRand, pow_succ]
    omega

/-- For at least three shares, `bczOps` is at most `coronOps`.
At two shares the counts are 15 and 11 respectively. -/
theorem bczOps_le_coronOps (n : ℕ) (hn : 3 ≤ n) : bczOps n ≤ coronOps n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rw [bczOps, coronOps, show m + 1 + 1 = m + 2 from rfl]
    omega

/-- For at least two shares, `bczRand` is at most `coronRand`. Both equal two at two shares. -/
theorem bczRand_le_coronRand (n : ℕ) (hn : 2 ≤ n) : bczRand n ≤ coronRand n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bczRand, coronRand, show m + 1 + 1 = m + 2 from rfl]
    omega

theorem bczOps_isTheta : IsThetaAtTop bczOps fun n => 2 ^ n := by
  exact isThetaAtTop_two_pow_of_closed_form bczOps 10 6 13 (by decide) bczOps_closed

theorem bczRand_isTheta : IsThetaAtTop bczRand fun n => 2 ^ n := by
  have h : IsThetaAtTop (fun n => 2 * bczRand n) (fun n => 2 ^ n) := by
    apply isThetaAtTop_two_pow_of_closed_form _ 3 2 4 (by decide)
    intro n hn
    have hr := bczRand_closed n hn
    rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [Nat.sub_add_cancel hn]
    omega
  refine (isThetaAtTop_iff _ _).mpr ⟨?_, ?_⟩
  · exact IsBigOAtTop.trans (isBigOAtTop_of_le fun n => Nat.le_mul_of_pos_left _ (by decide)) h.1
  · exact IsBigOAtTop.trans h.2 ((isBigOAtTop_iff _ _).mpr ⟨2, 0, fun _ _ => le_rfl⟩)

theorem coronOps_isTheta : IsThetaAtTop coronOps fun n => 2 ^ n := by
  exact isThetaAtTop_two_pow_of_eventual_closed_form coronOps 14 12 21 2 (by decide) coronOps_closed

/-- The operation recurrence `bczOps` has no polynomial bound in the number of shares. -/
theorem not_isPolyBounded_bczOps : ¬ IsPolyBounded bczOps := by
  exact not_isPolyBounded_of_isThetaAtTop_two_pow bczOps_isTheta

/-! ### The function `C n` as a program -/

section Program

variable {k inputCount : ℕ}

/-- The function `C n` of Bettale, Coron and Zeitoun as a program.
The list `xs` has the `n + 1` input wires. The result has the `n` output wires. -/
def bczCM (base : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, _ => pure []
  | 1, xs => do
      let x₁ ← getWire xs 0
      let x₂ ← getWire xs 1
      let d ← Word.xor x₁ x₂
      pure [d]
  | n + 2, xs => do
      let ys ← refreshFirstM base xs
      let y₁ ← getWire ys 0
      let rest := ys.drop 1
      let psis ← rest.mapM fun y => Word.psi y₁ y
      let p₁ ← getWire psis 0
      let z₁ ← if (n + 2) % 2 = 0 then Word.xor y₁ p₁ else pure p₁
      let zs := z₁ :: psis.drop 1
      let as ← bczCM base (n + 1) rest
      let bs ← bczCM base (n + 1) zs
      let sums ← ((as.take n).zip (bs.take n)).mapM fun p => Word.add p.1 p.2
      let aLast ← getWire as n
      let bLast ← getWire bs n
      pure (sums ++ [aLast, bLast])

end Program

/-- The gate count of `bczCM` in the gate basis of this library. -/
def bczGates : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * bczGates (n + 1) + 5 * (n + 2) - 2 + (if (n + 2) % 2 = 0 then 1 else 0)

/-- The program of the conversion for `n` shares: `C n (x₁, …, x_n, 0)`. -/
def bczB2ABody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + bczRand n) (List (List WireId)) := do
  let z ← Word.const 0
  let ds ← bczCM (randId 1 n 0) n (shareIds n 0 ++ [z])
  pure [ds]

/-- The conversion circuit of Bettale, Coron and Zeitoun for `n` shares on `k`-bit words. -/
def bczB2A (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (bczRand n) (bczB2ABody n k)

namespace BCZ

open Word

variable {k N base n : ℕ}

/-- Read the wire in a list at the given index. -/
def read (s : Word.State k N) (xs : List WireId) (x : Fin N → BitVec k) (i : ℕ) : BitVec k :=
  valAt s x (xs.getD i 0)

/-- Each mask refreshes one tail share. Intermediate accumulators omit a mask. -/
structure RefreshTrace (s t : Word.State k N) (base n : ℕ) (xs : List WireId)
    (a : WireId) (ys : List WireId) : Prop where
  read : ∀ x (i : Fin n), BCZ.read t ys x i =
    BCZ.read s xs x (i.val + 1) ^^^ valAt s x (base + s.nextRand + i.val)
  gate : ∀ j, N + s.size ≤ j → j < N + t.size →
    j = a ∨ (∃ i : Fin n, j = ys.getD i.val 0) ∨
      ∃ i : Fin n, ∀ x y, BCZ.read s xs x 0 = BCZ.read s xs y 0 →
        (∀ l : Fin n, l ≠ i → valAt s x (base + s.nextRand + l.val) =
          valAt s y (base + s.nextRand + l.val)) → valAt t x j = valAt t y j

/-- Each gate uses the pivot and one tail share. -/
structure PsiTrace (s t : Word.State k N) (n : ℕ) (a : WireId) (ys zs : List WireId) : Prop where
  read : ∀ x (i : Fin n), BCZ.read t zs x i =
    if n % 2 = 0 ∧ i.val = 0 then valAt s x a ^^^ goubinPhi (valAt s x a) (BCZ.read s ys x i)
    else goubinPhi (valAt s x a) (BCZ.read s ys x i)
  gate : ∀ j, N + s.size ≤ j → j < N + t.size → ∃ i : Fin n, ∀ x y,
    valAt s x a = valAt s y a → BCZ.read s ys x i = BCZ.read s ys y i →
      valAt t x j = valAt t y j

/-- Project probes on merged outputs onto the two child output lists. -/
structure MergeTrace (s t : Word.State k N) (n : ℕ) (as bs ds : List WireId) : Prop where
  gate : ∀ j, N + s.size ≤ j → j < N + t.size → j ∈ ds
  select : ∀ D : Finset WireId, (∀ j ∈ D, j ∈ ds) → ∃ A B : Finset WireId,
    (∀ j ∈ A, j ∈ as) ∧ (∀ j ∈ B, j ∈ bs) ∧ A.card ≤ D.card ∧ B.card ≤ D.card ∧
    A.card + B.card ≤ D.card + n ∧
    ∀ x y, (∀ j ∈ A ∪ B, valAt s x j = valAt s y j) → ∀ j ∈ D, valAt t x j = valAt t y j

/-- Classify each probe before recursion. Each probe uses one local request or
one coordinate of the refreshed tail together with the pivot. -/
theorem select_local {s u v : Word.State k N} {a : WireId} {xs ys zs : List WireId} {g d : ℕ}
    (hn : 2 ≤ n) (hr : base+s.nextRand+n ≤ N) (hu : Step s u (2*n) n 0) (hv : Step u v g 0 d)
    (hy : Valid u ys) (ly : ys.length = n) (tr : RefreshTrace s u base n xs a ys)
    (tp : PsiTrace u v n a ys zs)
    (hpivot : ∀ x, valAt u x a = pivot (ports (n+1) s xs x) (masks n base s x))
    (C : Finset WireId) (hc : ∀ j ∈ C, Region base s v j) :
    ∃ (L : Finset ℕ) (slot : ℕ → Fin n) (T : Finset (Fin n)), L.card + T.card ≤ C.card ∧
      ∀ x y, LocalMatch L slot (ports (n+1) s xs x) (ports (n+1) s xs y)
        (masks n base s x) (masks n base s y) →
        TailMatch T (ports (n+1) s xs x) (ports (n+1) s xs y)
          (masks n base s x) (masks n base s y) →
        ∀ j ∈ C, valAt v x j = valAt v y j := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let p := ports (n+1) s xs
  let r := masks n base s
  let direct (j : ℕ) (i : Fin n) := ∀ x y, p x 0 = p y 0 →
    (∀ l, l ≠ i → r x l = r y l) → valAt v x j = valAt v y j
  let tail (j : ℕ) (i : Fin n) := ∀ x y, pivot (p x) (r x) = pivot (p y) (r y) →
    rest (p x) (r x) i = rest (p y) (r y) i → valAt v x j = valAt v y j
  have hrest (x) (i : Fin n) : read u ys x i = rest (p x) (r x) i := tr.read x i
  have cover (j : ℕ) : ∃ i, j ∈ C → direct j i ∨ tail j i := by
    by_cases hj : j ∈ C
    · rcases hc j hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · by_cases early : j < N + u.size
        · rcases tr.gate j h₁ early with e | ⟨i, e⟩ | ⟨i, h⟩
          · refine ⟨i₀, fun _ => Or.inr fun x y he _ => ?_⟩
            rw [hv.old _ _ early, hv.old _ _ early, e, hpivot, hpivot]
            exact he
          · have hi : i.val < ys.length := i.isLt.trans_eq ly.symm
            have hj' : j < N + u.size := by
              rw [e, ← List.getElem_eq_getD (h := hi)]
              exact hy.get i hi
            refine ⟨i, fun _ => Or.inr fun x y _ he => ?_⟩
            rw [hv.old _ _ hj', hv.old _ _ hj', e]
            exact (hrest x i).trans (he.trans (hrest y i).symm)
          · refine ⟨i, fun _ => Or.inl fun x y h₀ hm => ?_⟩
            rw [hv.old _ _ early, hv.old _ _ early]
            exact h x y h₀ hm
        · obtain ⟨i, h⟩ := tp.gate j (by omega) h₂
          refine ⟨i, fun _ => Or.inr fun x y he he' => h x y ?_ ?_⟩
          · rw [hpivot, hpivot]
            exact he
          · rw [hrest, hrest, he']
      · rw [hv.rand, hu.rand] at h₂
        let l : Fin n := ⟨j - (base+s.nextRand), (Nat.sub_lt_iff_lt_add h₁).mpr
          (by rw [Nat.add_comm n, Nat.add_assoc]; exact h₂)⟩
        obtain ⟨i, hi⟩ : ∃ i : Fin n, l ≠ i := by
          by_cases h : l.val = 0
          · exact ⟨⟨1, hn⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
          · exact ⟨i₀, fun e => h (congrArg Fin.val e)⟩
        refine ⟨i, fun _ => Or.inl fun x y _ hm => ?_⟩
        have hlt : j < base+s.nextRand+n := by rw [Nat.add_assoc]; exact h₂
        have hj' : j < N + s.size := hlt.trans_le (hr.trans (Nat.le_add_right _ _))
        rw [(hu.trans hv).old _ _ hj', (hu.trans hv).old _ _ hj']
        have hh : valAt s x (base+s.nextRand+l.val) = valAt s y (base+s.nextRand+l.val) :=
          hm l hi
        rwa [show base+s.nextRand+l.val = j from Nat.add_sub_of_le h₁] at hh
    · exact ⟨i₀, fun h => False.elim (hj h)⟩
  let slot := fun j => (cover j).choose
  let L := C.filter fun j => direct j (slot j)
  let D := C.filter fun j => ¬direct j (slot j)
  refine ⟨L, slot, D.image slot, ?_, fun x y hl ht j hj => ?_⟩
  · exact (Nat.add_le_add_left Finset.card_image_le _).trans_eq
      (Finset.card_filter_add_card_filter_not (s := C) (p := fun j => direct j (slot j)))
  · by_cases h : direct j (slot j)
    · obtain ⟨h₀, hm⟩ := hl j (Finset.mem_filter.mpr ⟨hj,h⟩)
      exact h x y h₀ hm
    · have h' : tail j (slot j) := ((cover j).choose_spec hj).resolve_left h
      obtain ⟨hp, hr⟩ := ht (slot j)
        (Finset.mem_image_of_mem _ (show j ∈ D from Finset.mem_filter.mpr ⟨hj,h⟩))
      exact h' x y hp hr

private def refreshStep (base : ℕ) (p : WireId × List WireId) (a : WireId) :
    BuildM (wordSignature k) N (WireId × List WireId) := do
  let r ← freshRand base
  let y ← Word.xor a r
  let b ← Word.xor p.1 r
  pure (b, p.2 ++ [y])

private theorem xor_append (xs : List (BitVec k)) (z : BitVec k) :
    xs.foldr (· ^^^ ·) z = xs.foldr (· ^^^ ·) 0 ^^^ z := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.foldr_cons, ih, List.foldr_cons, BitVec.xor_assoc]

private structure FoldTrace (s t : Word.State k N) (base a b : WireId)
    (ys xs zs : List WireId) : Prop where
  pre : ∃ us, zs = ys ++ us
  item : ∀ x i, i < xs.length → read t zs x (ys.length + i) =
    read s xs x i ^^^ valAt s x (base + s.nextRand + i)
  gate : ∀ j, N + s.size ≤ j → j < N + t.size →
    j = b ∨ j ∈ zs ∨ ∃ i, i < xs.length ∧ ∀ x y, valAt s x a = valAt s y a →
      (∀ l, l < xs.length → l ≠ i → valAt s x (base + s.nextRand + l) =
        valAt s y (base + s.nextRand + l)) → valAt t x j = valAt t y j

private theorem refresh_fold (s : Word.State k N) (a : WireId) (ys xs : List WireId)
    (ha : a < N + s.size) (hy : Valid s ys) (hx : Valid s xs)
    (hr : base + s.nextRand + xs.length ≤ N) :
    ∃ b zs t, xs.foldlM (refreshStep base) (a, ys) s = ((b, zs), t) ∧
      Step s t (2 * xs.length) xs.length 0 ∧ b < N + t.size ∧ Valid t zs ∧
      zs.length = ys.length + xs.length ∧
      (∀ x, valAt t x b ^^^ (zs.map (valAt t x)).foldr (· ^^^ ·) 0 =
        valAt s x a ^^^ (ys.map (valAt s x)).foldr (· ^^^ ·) 0 ^^^
          (xs.map (valAt s x)).foldr (· ^^^ ·) 0) ∧ FoldTrace s t base a b ys xs zs := by
  induction xs generalizing s a ys with
  | nil =>
    exact ⟨a, ys, s, rfl, by simpa using Step.refl s, ha, hy, rfl, by simp,
      ⟨⟨[], by simp⟩, by simp, fun _ h h' => False.elim (Nat.not_lt_of_ge h h')⟩⟩
  | cons u us ih =>
    rw [List.length_cons] at hr
    obtain ⟨v, w, t, z, c, ev, ew, et, ht, hz, hc, gates, vt⟩ :=
      run_maskPair s (base := base) (by omega) (hx u (by simp)) ha
    have hys : Valid t (ys ++ [z]) := by
      intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact ht.valid (hy j h)
      · exact (List.mem_singleton.mp h).symm ▸ hz
    have hus : Valid s us := fun j hj => hx j (by simp [hj])
    obtain ⟨b, zs, q, eq, hq, hb, hzs, len, vq, tr⟩ :=
      ih t c (ys ++ [z]) hc hys (ht.keep hus) (by rw [ht.rand]; omega)
    obtain ⟨rs, hrs⟩ := tr.pre
    have next (x) (i : ℕ) (hi : i < us.length) :
        valAt t x (base + t.nextRand + i) = valAt s x (base + s.nextRand + (i + 1)) := by
      rw [ht.rand, show base + (s.nextRand + 1) + i = base + s.nextRand + (i + 1) by omega]
      exact ht.old _ _ (by omega)
    refine ⟨b, zs, q, ?_, (ht.trans hq).cast (by simp; omega) (by simp; omega) rfl,
      hb, hzs, by simp [len]; omega, fun x => ?_,
      ⟨⟨z :: rs, by simp [hrs]⟩, ?_, ?_⟩⟩
    · simp only [List.foldlM_cons, refreshStep, BuildM.bind_apply, BuildM.pure_apply,
        ev, ew, et, eq]
    · rw [vq, List.map_append, List.foldr_append, List.map_singleton, List.foldr_cons,
        List.foldr_nil, xor_append, ht.map hy, ht.map hus, (vt x).1, (vt x).2,
        List.map_cons, List.foldr_cons]
      rw [show ∀ z : BitVec k, z ^^^ 0 = z by simp]
      have cancel (a b c d z : BitVec k) :
          (a ^^^ z) ^^^ (b ^^^ (c ^^^ z)) ^^^ d = a ^^^ b ^^^ (c ^^^ d) := by
        calc
          _ = (a ^^^ b ^^^ (c ^^^ d)) ^^^ (z ^^^ z) := by ac_rfl
          _ = _ := by simp
      exact cancel _ _ _ _ _
    · intro x i hi
      cases i with
      | zero =>
        have he : zs.getD ys.length 0 = z := by
          rw [hrs, List.append_assoc, ← List.getElem_eq_getD (h := by simp),
            List.getElem_append_right le_rfl]
          simp
        change valAt q x (zs.getD ys.length 0) = valAt s x u ^^^ valAt s x (base + s.nextRand)
        rw [he, hq.old _ _ hz, (vt x).1]
      | succ i =>
        have hi' : i < us.length := Nat.lt_of_succ_lt_succ hi
        rw [show ys.length + i.succ = (ys ++ [z]).length + i by simp; omega, tr.item x i hi',
          next x i hi']
        unfold read
        rw [List.getD_cons_succ, ← List.getElem_eq_getD (h := hi'), ht.old _ _ (hus.get i hi')]
    · intro j hj hj'
      by_cases early : j < N + t.size
      · rcases gates j hj early with rfl | rfl
        · exact Or.inr (Or.inl (by simp [hrs]))
        · cases us with
          | nil =>
            have e : j = b := congrArg (fun r => r.1.1) eq
            exact Or.inl e
          | cons u' us =>
            refine Or.inr (Or.inr ⟨1, by simp, fun x y hxy hmask => ?_⟩)
            rw [hq.old _ _ hc, hq.old _ _ hc, (vt x).2, (vt y).2, hxy]
            exact congrArg (valAt s y a ^^^ ·) (hmask 0 (by simp) (by decide))
      · rcases tr.gate j (by omega) hj' with h | h | ⟨i, hi, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨i+1, Nat.succ_lt_succ hi, fun x y hxy hmask => h x y ?_ ?_⟩)
          · rw [(vt x).2, (vt y).2, hxy]
            exact congrArg (valAt s y a ^^^ ·) (hmask 0 (by simp) (by omega))
          · intro l hl hne
            rw [next x l hl, next y l hl]
            exact hmask _ (Nat.succ_lt_succ hl) (by omega)

/-- Refresh all shares. Track the new wires and the XOR of their values. -/
theorem run_refreshFirst (s : Word.State k N) (xs : List WireId) (hx : Valid s xs)
    (hl : xs.length = n + 1) (hr : base + s.nextRand + n ≤ N) :
    ∃ a ys t, refreshFirstM base xs s = (a :: ys, t) ∧
      Step s t (2 * n) n 0 ∧ a < N + t.size ∧ Valid t ys ∧ ys.length = n ∧
      (∀ x, valAt t x a ^^^ (ys.map (valAt t x)).foldr (· ^^^ ·) 0 =
        (xs.map (valAt s x)).foldr (· ^^^ ·) 0) ∧ RefreshTrace s t base n xs a ys := by
  cases xs with
  | nil => simp at hl
  | cons a xs =>
    have len : xs.length = n := by simpa using hl
    subst n
    obtain ⟨b, zs, t, et, ht, hb, hz, lz, vt, tr⟩ :=
      refresh_fold s a [] xs (hx _ (by simp)) (by simp [Valid])
        (fun j hj => hx j (by simp [hj])) hr
    refine ⟨b, zs, t, ?_, ht, hb, hz, by simpa using lz, fun x => ?_, ⟨?_, ?_⟩⟩
    · simp only [refreshFirstM, BuildM.bind_apply, BuildM.pure_apply]
      unfold refreshStep at et
      rw [et]
    · simpa using vt x
    · intro x i
      simpa [read] using tr.item x i i.isLt
    · intro j hj hj'
      rcases tr.gate j hj hj' with h | h | ⟨i, hi, h⟩
      · exact Or.inl h
      · obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
        simp only [List.length_nil, Nat.zero_add] at lz
        exact Or.inr (Or.inl ⟨⟨i, hi.trans_eq lz⟩, h.symm.trans (List.getElem_eq_getD _)⟩)
      · exact Or.inr (Or.inr ⟨⟨i, hi⟩, fun x y ha hm => h x y ha
          (fun l hl hne => hm ⟨l, hl⟩ (fun e => hne (congrArg Fin.val e)))⟩)

private def psis (n : ℕ) (a : WireId) (ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ps ← ys.mapM fun y => Word.psi a y
  let p ← getWire ps 0
  let z ← if n % 2 = 0 then Word.xor a p else pure p
  pure (z :: ps.drop 1)

private theorem psi_gates (s t : Word.State k N) (a : WireId) (ys ps : List WireId)
    (ha : a < N + s.size) (hy : Valid s ys) (et : ys.mapM (Word.psi a) s = (ps,t)) :
    ∀ j, N + s.size ≤ j → j < N + t.size → ∃ b ∈ ys, ∀ x y,
      valAt s x a = valAt s y a → valAt s x b = valAt s y b → valAt t x j = valAt t y j := by
  induction ys generalizing s ps with
  | nil =>
    have e : s = t := congrArg Prod.snd et
    subst t
    exact fun _ h h' => False.elim (Nat.not_lt_of_ge h h')
  | cons b ys ih =>
    have hb := hy b (by simp)
    have ht : Valid s ys := fun i hi => hy i (by simp [hi])
    obtain ⟨u, eu, hu, vu⟩ := run_xor s ha hb
    obtain ⟨v, ev, hv, vv⟩ := run_sub u hu.last (hu.valid hb)
    obtain ⟨qs, q, eq⟩ : ∃ qs q, ys.mapM (Word.psi a) v = (qs,q) := ⟨_, _, rfl⟩
    have ee : Word.psi a b s = (N + u.size, v) := by
      simp only [Word.psi, BuildM.bind_apply, eu, ev]
    rw [List.mapM_cons] at et
    simp only [BuildM.bind_apply, BuildM.pure_apply, ee, eq] at et
    have e : q = t := congrArg Prod.snd et
    subst q
    have h := hu.trans hv
    intro j hj hj'
    by_cases he : j < N + v.size
    · obtain ⟨zs, w, ew, hw, _⟩ := run_mapM v ys (Word.psi a) 2 1
        (fun x l => goubinPhi (valAt v x a) (valAt v x l)) (by
          intro l hl r i d hr
          obtain ⟨p, ep, hp, vp⟩ :=
            run_psi r (hr.valid (h.valid ha)) (hr.valid (h.valid (ht l hl)))
          refine ⟨_, p, ep, hp, by rw [hp.size]; exact Nat.lt_succ_self _, fun x => ?_⟩
          rw [vp, hr.old x _ (h.valid ha), hr.old x _ (h.valid (ht l hl))]
          rfl)
      have e : w = t := congrArg Prod.snd (ew.symm.trans eq)
      subst w
      refine ⟨b, by simp, fun x y hx hy => ?_⟩
      rw [hw.old x j he, hw.old y j he]
      rw [hv.size, hu.size] at he
      rcases (show j = N + s.size ∨ j = N + u.size by rw [hu.size]; omega) with rfl | rfl
      · rw [hv.old x _ hu.last, hv.old y _ hu.last, vu, vu, hx, hy]
      · rw [vv, vv, vu, vu, hu.old x _ hb, hu.old y _ hb, hx, hy]
    · obtain ⟨c, hc, hval⟩ := ih v qs (h.valid ha) (h.keep ht) eq j (by omega) hj'
      refine ⟨c, by simp [hc], fun x y hx hy' => hval x y ?_ ?_⟩
      · rw [h.old x _ ha, h.old y _ ha, hx]
      · rw [h.old x _ (ht c hc), h.old y _ (ht c hc), hy']

private theorem run_psis (s : Word.State k N) (a : WireId) (ys : List WireId)
    (ha : a < N + s.size) (hy : Valid s ys) (hl : ys.length = n) (hn : 0 < n) :
    ∃ zs t, psis n a ys s = (zs,t) ∧
      Step s t (2 * n + if n % 2 = 0 then 1 else 0) 0 n ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x, (zs.map (valAt t x)).foldr (· ^^^ ·) 0 =
        goubinPhi (valAt s x a) ((ys.map (valAt s x)).foldr (· ^^^ ·) 0)) ∧
      PsiTrace s t n a ys zs := by
  let v (x : Fin N → BitVec k) := goubinPhi (valAt s x a) ∘ valAt s x
  obtain ⟨ps, u, eu, hu, hp, lp, vu⟩ := run_mapM s ys (Word.psi a) 2 1 v (by
    intro b h t i j ht
    obtain ⟨w, ew, hw, vw⟩ := run_psi t (ht.valid ha) (ht.valid (hy b h))
    refine ⟨N + t.size + 1, w, ew, hw, by rw [hw.size]; exact Nat.lt_succ_self _, fun x => ?_⟩
    rw [vw, ht.old _ _ ha, ht.old _ _ (hy b h)]
    rfl)
  rw [hl, Nat.mul_comm n 2, Nat.mul_one] at hu
  rw [hl] at lp
  have gate (j) (hj : N + s.size ≤ j) (hj' : j < N + u.size) :
      ∃ i : Fin n, ∀ x y, valAt s x a = valAt s y a → read s ys x i = read s ys y i →
        valAt u x j = valAt u y j := by
    obtain ⟨b, hb, h⟩ := psi_gates s u a ys ps ha hy eu j hj hj'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [List.getElem_eq_getD 0] at h
    exact ⟨⟨i, hi.trans_eq hl⟩, h⟩
  have item (x) (i : Fin n) :
      read u ps x i = goubinPhi (valAt s x a) (read s ys x i) := by
    have e := congrArg (fun l => l[i.val]?) (vu x)
    have hi : i.val < ps.length := i.isLt.trans_eq lp.symm
    have hi' : i.val < ys.length := i.isLt.trans_eq hl.symm
    simpa [read, v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      ← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hi')] using e
  cases ps with
  | nil => simp [← lp] at hn
  | cons p ps =>
    have eg : getWire (p :: ps) 0 u = (p, u) := BuildM.getWire_eq _ _ _ (by simp)
    have hv (x) : goubinPhi (valAt s x a) ((ys.map (valAt s x)).foldr (· ^^^ ·) 0) =
        ((p :: ps).map (valAt u x)).foldr (· ^^^ ·) (if n % 2 = 0 then valAt s x a else 0) := by
      rw [goubinPhi_foldr_xor, List.length_map, hl, List.map_map, vu]
    by_cases he : n % 2 = 0
    · obtain ⟨t, et, ht, vt⟩ := run_xor u (hu.valid ha) (hp p (by simp))
      refine ⟨(N + u.size) :: ps, t, ?_, (hu.trans ht).cast (by simp [he]) rfl rfl,
        ?_, lp, fun x => ?_, ⟨?_, ?_⟩⟩
      · simp only [psis, BuildM.bind_apply, BuildM.pure_apply, eu, eg, he, ↓reduceIte, et,
          List.drop_succ_cons, List.drop_zero]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ht.last
        · exact ht.valid (hp _ (by simp [hb]))
      · have hps : Valid u ps := fun b hb => hp b (by simp [hb])
        rw [hv, ite_eq_left he, xor_append _ (valAt s x a), List.map_cons, List.foldr_cons,
          vt, hu.old _ _ ha,
          ht.map hps, List.map_cons, List.foldr_cons]
        ac_rfl
      · intro x i
        rw [← item x i]
        by_cases hi : i.val = 0
        · rw [ite_eq_left ⟨he, hi⟩]
          simp only [read, hi]
          exact (vt x).trans (by rw [hu.old _ _ ha]; rfl)
        · rw [ite_eq_right (fun h => hi h.2)]
          have e : ((N + u.size) :: ps).getD i.val 0 = (p :: ps).getD i.val 0 := by
            cases h : i.val with
            | zero => exact False.elim (hi h)
            | succ j => rfl
          unfold read
          rw [e]
          apply ht.old
          rw [← List.getElem_eq_getD (h := i.isLt.trans_eq lp.symm)]
          exact hp.get _ _
      · intro j hj hj'
        by_cases hj'' : j < N + u.size
        · obtain ⟨i, hi⟩ := gate j hj hj''
          exact ⟨i, fun x y hx hy' => by rw [ht.old _ _ hj'', ht.old _ _ hj'', hi x y hx hy']⟩
        · have e : j = N + u.size := by rw [ht.size] at hj'; omega
          subst j
          let i : Fin n := ⟨0, hn⟩
          have ep (x) : valAt u x p = goubinPhi (valAt s x a) (read s ys x i) := item x i
          refine ⟨i, fun x y hx hy' => ?_⟩
          rw [vt, vt, hu.old _ _ ha, hu.old _ _ ha, ep, ep, hx, hy']
    · refine ⟨p :: ps, u, ?_, hu.cast (by simp [he]) rfl rfl, hp, lp, fun x => ?_,
        ⟨fun x i => ?_, gate⟩⟩
      · simp only [psis, BuildM.bind_apply, BuildM.pure_apply, eu, eg, he, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero]
      · rw [hv, ite_eq_right he]
      · rw [ite_eq_right (fun h => he h.1), item]

private def merge (n : ℕ) (as bs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let sums ← ((as.take n).zip (bs.take n)).mapM fun p => Word.add p.1 p.2
  let aLast ← getWire as n
  let bLast ← getWire bs n
  pure (sums ++ [aLast, bLast])

private theorem add_cover (s t : Word.State k N) (ps : List (WireId × WireId))
    (zs : List WireId) (h : ∀ p ∈ ps, p.1 < N + s.size ∧ p.2 < N + s.size)
    (et : ps.mapM (fun p => Word.add p.1 p.2) s = (zs,t)) :
    ∀ j, N + s.size ≤ j → j < N + t.size → j ∈ zs := by
  induction ps generalizing s zs with
  | nil =>
    have e : s = t := congrArg Prod.snd et
    subst t
    exact fun _ h h' => False.elim (Nat.not_lt_of_ge h h')
  | cons p ps ih =>
    obtain ⟨ha, hb⟩ := h p (by simp)
    obtain ⟨u, eu, hu, _⟩ := run_add s ha hb
    obtain ⟨ys, v, ev⟩ : ∃ ys v, ps.mapM (fun p => Word.add p.1 p.2) u = (ys,v) := ⟨_, _, rfl⟩
    simp only [List.mapM_cons, BuildM.bind_apply, BuildM.pure_apply, eu, ev] at et
    obtain ⟨rfl, rfl⟩ := et
    intro j hj hj'
    rcases hj.eq_or_lt with rfl | hj
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih u ys ?_ ev j (by rw [hu.size]; exact hj) hj')
      intro q hq
      have h' := h q (by simp [hq])
      exact ⟨hu.valid h'.1, hu.valid h'.2⟩

private theorem select_merge (s t : Word.State k N) (as bs zs : List WireId) (a b : WireId)
    (ha : a ∈ as) (hb : b ∈ bs) (ea : ∀ x, valAt t x a = valAt s x a)
    (eb : ∀ x, valAt t x b = valAt s x b)
    (hv : ∀ z ∈ zs, ∃ u ∈ as, ∃ v ∈ bs, ∀ x, valAt t x z = valAt s x u + valAt s x v)
    (D : Finset WireId) (hD : ∀ j ∈ D, j ∈ zs ++ [a, b]) : ∃ A B : Finset WireId,
    (∀ j ∈ A, j ∈ as) ∧ (∀ j ∈ B, j ∈ bs) ∧ A.card ≤ D.card ∧ B.card ≤ D.card ∧
    A.card + B.card ≤ D.card + zs.length ∧
    ∀ x y, (∀ j ∈ A ∪ B, valAt s x j = valAt s y j) → ∀ j ∈ D, valAt t x j = valAt t y j := by
  induction zs generalizing D with
  | nil =>
    refine ⟨D.filter (· = a), D.filter (· ≠ a), ?_, ?_, Finset.card_filter_le _ _,
      Finset.card_filter_le _ _, ?_, ?_⟩
    · intro j hj
      exact (Finset.mem_filter.mp hj).2.symm ▸ ha
    · intro j hj
      obtain ⟨hj, hne⟩ := Finset.mem_filter.mp hj
      have h : j = b := by simpa [hne] using hD j hj
      exact h.symm ▸ hb
    · exact (Finset.card_filter_add_card_filter_not (s := D) (p := (· = a))).le
    · intro x y he j hj
      by_cases h : j = a
      · subst j
        rw [ea, ea]
        exact he _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, rfl⟩))
      · have h' : j = b := by simpa [h] using hD j hj
        subst j
        rw [eb, eb]
        exact he _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩))
  | cons z zs ih =>
    obtain ⟨A, B, hA, hB, cA, cB, cAB, he⟩ :=
      ih (fun l hl => hv l (by simp [hl])) (D.erase z) (by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        exact (List.mem_cons.mp (hD j hj)).resolve_left hne)
    by_cases hz : z ∈ D
    · obtain ⟨u, hu, v, hv', eq⟩ := hv z (by simp)
      have hd := Finset.card_erase_add_one hz
      have ca := Finset.card_insert_le u A
      have cb := Finset.card_insert_le v B
      refine ⟨insert u A, insert v B, ?_, ?_, by omega, by omega, by rw [List.length_cons]; omega, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hu
        · exact hA j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hv'
        · exact hB j hj
      · intro x y h j hj
        by_cases e : j = z
        · subst j
          rw [eq, eq, h u (by simp), h v (by simp)]
        · exact he x y (fun l hl => h _ (Finset.union_subset_union
            (Finset.subset_insert _ _) (Finset.subset_insert _ _) hl)) _ (Finset.mem_erase.mpr ⟨e,hj⟩)
    · rw [Finset.erase_eq_of_notMem hz] at cA cB cAB he
      exact ⟨A, B, hA, hB, cA, cB, cAB.trans (by simp), he⟩

private theorem run_merge (s : Word.State k N) (as bs : List WireId)
    (ha : Valid s as) (hb : Valid s bs) (la : as.length = n + 1) (lb : bs.length = n + 1) :
    ∃ ds t, merge n as bs s = (ds,t) ∧ Step s t n 0 n ∧ Valid t ds ∧ ds.length = n + 2 ∧
      (∀ x, (ds.map (valAt t x)).sum = (as.map (valAt s x)).sum + (bs.map (valAt s x)).sum) ∧
      MergeTrace s t n as bs ds := by
  let pairs := (as.take n).zip (bs.take n)
  have hp : pairs.length = n := by simp [pairs, la, lb]
  have h₁ : pairs.map Prod.fst = as.take n := List.map_fst_zip (by simp [la, lb])
  have h₂ : pairs.map Prod.snd = bs.take n := List.map_snd_zip (by simp [la, lb])
  have mem₁ (p) (h : p ∈ pairs) : p.1 ∈ as := List.mem_of_mem_take
    (show p.1 ∈ as.take n by rw [← h₁]; exact List.mem_map_of_mem h)
  have mem₂ (p) (h : p ∈ pairs) : p.2 ∈ bs := List.mem_of_mem_take
    (show p.2 ∈ bs.take n by rw [← h₂]; exact List.mem_map_of_mem h)
  let v (x : Fin N → BitVec k) (p : WireId × WireId) := valAt s x p.1 + valAt s x p.2
  obtain ⟨zs, t, et, ht, hz, lz, vt⟩ := run_mapM s pairs
    (fun p => Word.add p.1 p.2) 1 1 v (by
      intro p h u i j hu
      have ha' := ha p.1 (mem₁ p h)
      have hb' := hb p.2 (mem₂ p h)
      obtain ⟨w, ew, hw, vw⟩ := run_add u (hu.valid ha') (hu.valid hb')
      refine ⟨_, w, ew, hw, hw.last, fun x => ?_⟩
      rw [vw, hu.old _ _ ha', hu.old _ _ hb'])
  have ia : n < as.length := by omega
  have ib : n < bs.length := by omega
  refine ⟨zs ++ [as[n], bs[n]], t, ?_, by simpa [hp] using ht,
    ?_, by simp [lz, hp], fun x => ?_, ⟨?_, ?_⟩⟩
  · unfold pairs at et
    simp only [merge, BuildM.bind_apply, BuildM.pure_apply,
      et, BuildM.getWire_eq _ _ _ ia, BuildM.getWire_eq _ _ _ ib]
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hz _ hd
    · simp at hd
      rcases hd with rfl | rfl
      · exact ht.valid (ha.get _ ia)
      · exact ht.valid (hb.get _ ib)
  · have sum_end (l : List WireId) (hl : l.length = n + 1) :
        (l.map (valAt s x)).sum =
          ((l.take n).map (valAt s x)).sum + valAt s x l[n] := by
      have e : l.take n ++ [l[n]] = l :=
        (List.take_append_getElem (by omega)).trans (List.take_of_length_le hl.le)
      simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        using congrArg (fun z => (z.map (valAt s x)).sum) e.symm
    have es : (zs.map (valAt t x)).sum =
        ((as.take n).map (valAt s x)).sum + ((bs.take n).map (valAt s x)).sum := by
      rw [vt, ← h₁, ← h₂, List.map_map, List.map_map]
      exact List.sum_map_add
    rw [List.map_append, List.sum_append, es, sum_end as la, sum_end bs lb]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ht.old _ _ (ha.get _ ia), ht.old _ _ (hb.get _ ib)]
    ac_rfl
  · intro j hj hj'
    exact List.mem_append_left _ (add_cover s t pairs zs
      (fun p h => ⟨ha _ (mem₁ p h), hb _ (mem₂ p h)⟩) et j hj hj')
  · have hv : ∀ z ∈ zs, ∃ u ∈ as, ∃ w ∈ bs, ∀ x, valAt t x z = valAt s x u + valAt s x w := by
      intro z h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have hi' := hi.trans_eq lz
      have hm := List.getElem_mem hi'
      refine ⟨_, mem₁ _ hm, _, mem₂ _ hm, fun x => ?_⟩
      have e := congrArg (fun l => l[i]?) (vt x)
      simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', v] using e
    have h := select_merge s t as bs zs as[n] bs[n] (List.getElem_mem ia) (List.getElem_mem ib)
      (fun x => ht.old _ _ (ha.get _ ia)) (fun x => ht.old _ _ (hb.get _ ib)) hv
    rw [lz, hp] at h
    exact h

private theorem cm_succ (s : Word.State k N) (base n : ℕ) (xs : List WireId) :
    bczCM base (n + 2) xs s = (do
      let ys ← refreshFirstM base xs
      let y ← getWire ys 0
      let zs ← psis (n + 2) y (ys.drop 1)
      let as ← bczCM base (n + 1) (ys.drop 1)
      let bs ← bczCM base (n + 1) zs
      merge n as bs : BuildM (wordSignature k) N (List WireId)) s := by
  rw [bczCM]
  by_cases he : (n + 2) % 2 = 0 <;> simp only [psis, he, ↓reduceIte] <;> rfl

/-- The recursive builder returns valid wires and meets the cost bounds.
For a positive output count the sum of the outputs equals the XOR of the inputs. -/
theorem run_cm (s : Word.State k N) (n : ℕ) (xs : List WireId)
    (hx : Valid s xs) (hl : xs.length = n + 1) (hr : base + s.nextRand + bczRand n ≤ N) :
    ∃ ds t d, bczCM base n xs s = (ds,t) ∧ Step s t (bczGates n) (bczRand n) d ∧
      Valid t ds ∧ ds.length = n ∧
      ∀ x, 1 ≤ n → (ds.map (valAt t x)).sum = (xs.map (valAt s x)).foldr (· ^^^ ·) 0 := by
  induction n generalizing s xs with
  | zero => exact ⟨[], s, 0, rfl, Step.refl s, by simp [Valid], rfl, by simp⟩
  | succ n ih =>
    cases n with
    | zero =>
      have h₀ : 0 < xs.length := by omega
      have h₁ : 1 < xs.length := by omega
      obtain ⟨t, et, ht, vt⟩ := run_xor s (hx.get 0 h₀) (hx.get 1 h₁)
      refine ⟨[N + s.size], t, 0, ?_, ht, by simpa [Valid] using ht.last, rfl, fun x _ => ?_⟩
      · simp only [bczCM, BuildM.bind_apply, BuildM.pure_apply, BuildM.getWire_eq _ _ _ h₀,
          BuildM.getWire_eq _ _ _ h₁, et]
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
        simpa using vt x
    | succ n =>
      rw [bczRand] at hr
      obtain ⟨a, ys, u, eu, hu, ha, hy, ly, vu, _⟩ :=
        run_refreshFirst s xs hx hl (base := base) (by omega)
      have eg : getWire (a :: ys) 0 u = (a,u) := BuildM.getWire_eq _ _ _ (by simp)
      obtain ⟨zs, v, ev, hv, hz, lz, vv, _⟩ := run_psis u a ys ha hy ly (by omega)
      obtain ⟨as, w, da, ew, hw, hA, lA, vw⟩ :=
        ih v ys (hv.keep hy) ly (by rw [hv.rand, hu.rand]; omega)
      obtain ⟨bs, q, db, eq, hq, hB, lB, vq⟩ :=
        ih w zs (hw.keep hz) lz (by rw [hw.rand, hv.rand, hu.rand]; omega)
      obtain ⟨ds, t, et, ht, hd, ld, vt, _⟩ := run_merge q as bs (hq.keep hA) hB lA lB
      have step := (((hu.trans hv).trans hw).trans hq).trans ht
      refine ⟨ds, t, _, ?_, step.cast ?_ ?_ rfl, hd, ld, fun x _ => ?_⟩
      · rw [cm_succ]
        simp only [BuildM.bind_apply, eu, eg, List.drop_succ_cons, List.drop_zero,
          ev, ew, eq, et]
      · rw [bczGates]
        omega
      · rw [bczRand]
        omega
      · rw [vt, hq.map hA, vw x (by omega), vq x (by omega), hw.map hz, hv.map hy,
          vv, add_comm, goubinPhi_add, vu]

theorem run_body (n k : ℕ) :
    ∃ ds t d, (bczB2ABody n k).run' = ([ds],t) ∧
      Step (BuildState.empty _ _) t (bczGates n + 1) (bczRand n) d ∧
      Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Fin n → BitVec k) (ρ : Fin (bczRand n) → BitVec k), 1 ≤ n →
        (ds.map (valAt t (inputs x ρ))).sum = xorSum (x 0) := by
  let s := BuildState.empty (wordSignature k) (1 * n + bczRand n)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  let z := 1 * n + bczRand n + s.size
  have hx : Valid u (shareIds n 0 ++ [z]) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact valid_shares u 0 (by decide) _ h
    · exact (List.mem_singleton.mp h).symm ▸ hu.last
  obtain ⟨ds, t, d, et, ht, hd, ld, vt⟩ :=
    run_cm u n _ hx (by simp [shareIds]) (base := randId 1 n 0)
      (by simp [hu.rand, randId, s, BuildState.empty])
  refine ⟨ds, t, d, ?_, (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _)
    (Nat.zero_add _), hd, ld, fun x ρ hn => ?_⟩
  · change bczB2ABody n k s = _
    simp only [bczB2ABody, BuildM.bind_apply, BuildM.pure_apply, eu, et, z]
  · have h : (shareIds n 0).map (valAt u (inputs x ρ)) = List.ofFn (x 0) :=
      map_shares u x ρ 0
    rw [vt _ hn, List.map_append, h, List.foldr_append, List.map_singleton,
      List.foldr_cons, List.foldr_nil]
    unfold z
    rw [vu]
    simp [xorSum]

private theorem split_region (s u t : Word.State k N) (P : Finset WireId)
    (h : ∀ j ∈ P, Region base s t j) :
    ∃ A B : Finset WireId, A.card + B.card = P.card ∧
      (∀ j ∈ A, Region base s u j) ∧ (∀ j ∈ B, Region base u t j) ∧
      ∀ j ∈ P, j ∈ A ∨ j ∈ B := by
  classical
  let pred := Region base s u
  refine ⟨P.filter pred, P.filter (fun j => ¬ pred j),
    Finset.card_filter_add_card_filter_not pred, ?_, ?_, ?_⟩
  · exact fun _ hj => (Finset.mem_filter.mp hj).2
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    rcases h j hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact Or.inl ⟨Nat.le_of_not_lt fun h => hj' (Or.inl ⟨lo,h⟩),hi⟩
    · exact Or.inr ⟨Nat.le_of_not_lt fun h => hj' (Or.inr ⟨lo,h⟩),hi⟩
  · intro j hj
    by_cases h : pred j <;> simp [hj, h]

private theorem region_bound {s t : Word.State k N} {j : WireId}
    (h : Region base s t j) (hr : base+t.nextRand ≤ N) : j < N+t.size := by
  rcases h with h | h
  · exact h.2
  · exact (h.2.trans_le hr).trans_le (Nat.le_add_right _ _)

private theorem ports_list (s : Word.State k N) (xs : List WireId) (hl : xs.length = n)
    (x : Words N k) : List.ofFn (ports n s xs x) = xs.map (valAt s x) := by
  apply List.ext_getElem (by simp [hl])
  intro i _ hi
  rw [List.length_map] at hi
  simp only [List.getElem_ofFn, List.getElem_map, ports, ← List.getElem_eq_getD (h := hi)]

private theorem keep_ports {s t : Word.State k N} {g r d : ℕ} {xs : List WireId}
    (h : Step s t g r d) (hx : Valid s xs) (hl : xs.length = n) (x : Words N k) :
    ports n t xs x = ports n s xs x := by
  apply List.ofFn_injective
  rw [ports_list _ _ hl, ports_list _ _ hl, h.map hx]

private theorem pivot_read {s u : Word.State k N} {xs ys : List WireId} {a : WireId}
    (hl : xs.length = n+1) (ly : ys.length = n)
    (tr : RefreshTrace s u base n xs a ys)
    (he : ∀ x, valAt u x a ^^^ (ys.map (valAt u x)).foldr (· ^^^ ·) 0 =
        (xs.map (valAt s x)).foldr (· ^^^ ·) 0) (x : Words N k) :
    valAt u x a = pivot (ports (n+1) s xs x) (masks n base s x) := by
  have hrest : ports n u ys x = rest (ports (n+1) s xs x) (masks n base s x) :=
    funext (tr.read x)
  unfold pivot xorSum
  rw [← hrest, ports_list _ _ hl, ports_list _ _ ly, ← he]
  simp [BitVec.xor_assoc]

private theorem child_inputs {s u v w : Word.State k N} {xs ys zs : List WireId} {a : WireId}
    {g r d g' r' d' : ℕ} (hv : Step u v g r d) (hw : Step v w g' r' d')
    (hy : Valid u ys) (ly : ys.length = n) (hz : Valid v zs) (lz : zs.length = n)
    (tr : RefreshTrace s u base n xs a ys) (tp : PsiTrace u v n a ys zs)
    (hp : ∀ x, valAt u x a = pivot (ports (n+1) s xs x) (masks n base s x)) :
    (∀ x, ports n v ys x = rest (ports (n+1) s xs x) (masks n base s x)) ∧
    (∀ x, ports n w zs x = right (ports (n+1) s xs x) (masks n base s x)) := by
  constructor
  · intro x
    rw [keep_ports hv hy ly]
    exact funext (tr.read x)
  · intro x
    rw [keep_ports hw hz lz]
    funext i
    change read v zs x i = _
    rw [tp.read, hp, tr.read]
    rfl

private theorem simulate_one (s t : Word.State k N) (xs ds : List WireId)
    (hx : Valid s xs) (hl : xs.length = 2) (e : bczCM base 1 xs s = (ds,t))
    (P O : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ j ∈ O, j ∈ ds) :
    SimulationAux 1 (bczRand 1) base s t xs P O := by
  by_cases h : P.card+O.card = 0
  · refine ⟨some ∅, fun _ => by simp [Budget], fun _ _ _ => ⟨Equiv.refl _, ?_⟩⟩
    rw [Finset.card_eq_zero.mp (show P.card = 0 by omega),
      Finset.card_eq_zero.mp (show O.card = 0 by omega)]
    simp
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
  obtain ⟨u, eu, hu, vu⟩ := run_xor s (hx a (by simp)) (hx b (by simp))
  have ex : bczCM base 1 [a,b] s = ([N + s.size],u) := by
    simp only [bczCM, BuildM.bind_apply, BuildM.pure_apply,
      BuildM.getWire_eq s [a,b] 0 (by simp), BuildM.getWire_eq s [a,b] 1 (by simp),
      List.getElem_cons_zero, List.getElem_cons_succ, eu]
  rw [ex] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨none, fun h' => show P.card + O.card = 1 by omega,
    fun X Y hXY => ⟨Equiv.refl _, ?_⟩⟩
  intro x y hX hY _ j hj
  have hj' : j = N+s.size := by
    rcases Finset.mem_union.mp hj with hj | hj
    · have hj := hp j hj
      rw [Region, hu.size, hu.rand, Nat.add_zero, ← Nat.add_assoc] at hj
      rcases hj with hj | hj
      · exact Nat.le_antisymm (Nat.le_of_lt_succ hj.2) hj.1
      · exact (Nat.not_lt_of_ge hj.1 hj.2).elim
    · exact List.mem_singleton.mp (ho j hj)
  change xorSum X = xorSum Y at hXY
  rw [← hX, ← hY, xorSum_two, xorSum_two] at hXY
  rw [hj', vu, vu]
  exact hXY

private theorem simulate_aux (s t : Word.State k N) (xs ds : List WireId)
    (hn : 1 ≤ n) (hx : Valid s xs) (hl : xs.length = n+1)
    (hr : base+s.nextRand+bczRand n ≤ N) (e : bczCM base n xs s = (ds,t))
    (P O : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ j ∈ O, j ∈ ds) :
    SimulationAux n (bczRand n) base s t xs P O := by
  induction n generalizing s t xs ds P O with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact simulate_one s t xs ds hx hl e P O hp ho
    | succ n =>
      have hr' := hr
      rw [bczRand] at hr'
      have hr₀ : base+s.nextRand+(n+2) ≤ N := by omega
      obtain ⟨a,ys,u,eu,hu,ha,hy,ly,vu,tr⟩ := run_refreshFirst s xs hx hl hr₀
      have eg : getWire (a :: ys) 0 u = (a,u) := BuildM.getWire_eq _ _ _ (by simp)
      obtain ⟨zs,v,ev,hv,hz,lz,_,tp⟩ := run_psis u a ys ha hy ly (by omega)
      have cv : v.nextRand = s.nextRand+(n+2) := by rw [hv.rand, hu.rand]; rfl
      have hr₁ : base+v.nextRand+bczRand (n+1) ≤ N := by omega
      obtain ⟨as,w,da,ew,hw,hA,lA,_⟩ := run_cm v (n+1) ys (hv.keep hy) ly hr₁
      have cw := hw.rand
      have hr₂ : base+w.nextRand+bczRand (n+1) ≤ N := by omega
      obtain ⟨bs,q,db,eq,hq,hB,lB,_⟩ := run_cm w (n+1) zs (hw.keep hz) lz hr₂
      obtain ⟨ws,f,ef,hf,_,_,_,tm⟩ := run_merge q as bs (hq.keep hA) hB lA lB
      rw [cm_succ] at e
      simp only [BuildM.bind_apply, eu, eg, List.drop_succ_cons, List.drop_zero,
        ev, ew, eq, ef] at e
      have hresult : (ws,f) = (ds,t) := e
      obtain ⟨hws,hf'⟩ := Prod.mk.inj hresult
      subst ds t
      obtain ⟨C,R,h₁,hC,hR,cr⟩ := split_region s v f P hp
      obtain ⟨A,S,h₂,hA',hS,as'⟩ := split_region v w f R hR
      obtain ⟨B,M,h₃,hB',hM,bm⟩ := split_region w q f S hS
      have hm (j) (hj : j ∈ M) : j ∈ ws := by
        rcases hM j hj with h | h
        · exact tm.gate j h.1 h.2
        · rw [hf.rand, Nat.add_zero] at h
          exact (Nat.not_lt_of_ge h.1 h.2).elim
      have hd (j) (hj : j ∈ O ∪ M) : j ∈ ws :=
        (Finset.mem_union.mp hj).elim (ho j) (hm j)
      obtain ⟨U,V,hU,hV,hu',hv',huv',sel⟩ := tm.select (O ∪ M) hd
      have duv := Finset.card_union_le O M
      have h₄ := ih v w ys as (by omega) (hv.keep hy) ly hr₁ ew A U hA' hU
      have h₅ := ih w q zs bs (by omega) (hw.keep hz) lz hr₂ eq B V hB' hV
      have hvp := pivot_read hl ly tr vu
      obtain ⟨hleft,hright⟩ := child_inputs hv hw hy ly hz lz tr tp hvp
      obtain ⟨L,slot,T,hlt,hlocal⟩ := select_local (by omega) hr₀ hu hv hy ly tr tp hvp C hC
      refine simulation_step (m := M.card) L slot T (by omega) (by omega)
        (hu'.trans duv) (hv'.trans duv) (by omega) (by rw [bczRand]; omega) hr cv cw
        h₄ h₅ hleft hright ?_
      intro x y hmask htail hax hbx
      have merged := sel x y (by
        intro j hj
        rcases Finset.mem_union.mp hj with h | h
        · rw [hq.old _ _ (hA j (hU j h)), hq.old _ _ (hA j (hU j h))]
          exact hax j (Finset.mem_union_right _ h)
        · exact hbx j (Finset.mem_union_right _ h))
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · rcases cr j hj with h | h
        · have hvalid := region_bound (hC _ h) (by omega)
          have step := (hw.trans hq).trans hf
          rw [step.old _ _ hvalid, step.old _ _ hvalid]
          exact hlocal x y hmask htail j h
        rcases as' j h with h | h
        · have hvalid := region_bound (hA' _ h) (by omega)
          have step := hq.trans hf
          rw [step.old _ _ hvalid, step.old _ _ hvalid]
          exact hax j (Finset.mem_union_left _ h)
        rcases bm j h with h | h
        · have hvalid := region_bound (hB' _ h) (by rw [hq.rand]; omega)
          rw [hf.old _ _ hvalid, hf.old _ _ hvalid]
          exact hbx j (Finset.mem_union_left _ h)
        · exact merged j (Finset.mem_union_right _ h)
      · exact merged j (Finset.mem_union_left _ hj)

/-- For a call with positive output count, valid inputs and enough random ports, simulate
the selected gates, masks and outputs when the total probe count is at most `n`. -/
theorem simulate (s t : Word.State k N) (xs ds : List WireId)
    (hn : 1 ≤ n) (hx : Valid s xs) (hl : xs.length = n+1)
    (hr : base+s.nextRand+bczRand n ≤ N) (e : bczCM base n xs s = (ds,t))
    (P O : Finset WireId) (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ j ∈ O, j ∈ ds)
    (h : P.card + O.card ≤ n) :
    Simulation n (bczRand n) base s t xs P O :=
  (simulate_aux s t xs ds hn hx hl hr e P O hp ho).simulate h

end BCZ

theorem bczB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (bczRand n) (bczB2ABody n k) = true := by
  obtain ⟨ds, t, d, et, ht, hd, ld, _⟩ := BCZ.run_body n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- The gate count of the circuit: the gates of `C n` and one constant gate. -/
theorem bczB2A_size (n k : ℕ) : (bczB2A n k).size = bczGates n + 1 := by
  obtain ⟨ds, t, d, et, ht, _⟩ := BCZ.run_body n k
  simp [bczB2A, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- The circuit declares `bczRand n` random word inputs by definition. -/
theorem bczB2A_randCount (n k : ℕ) : (bczB2A n k).randCount = bczRand n := rfl

/-- The gate count of the recursive call `C n` alone is at most `bczOps n`. -/
theorem bczGates_le_bczOps (n : ℕ) : bczGates n ≤ bczOps n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => exact le_rfl
    | succ m => rw [bczGates, bczOps]; split <;> omega

theorem two_pow_le_bczGates (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ bczGates n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bczGates, Nat.add_sub_cancel, pow_succ]
    rw [Nat.add_sub_cancel] at ih
    omega

/-- The gate count is of the order `2 ^ n`. -/
theorem bczGates_isTheta : IsThetaAtTop bczGates fun n => 2 ^ n := by
  refine (isThetaAtTop_iff _ _).mpr
    ⟨(isBigOAtTop_of_le bczGates_le_bczOps).trans bczOps_isTheta.1, ?_⟩
  refine (isBigOAtTop_iff _ _).mpr ⟨2, 1, fun n hn => ?_⟩
  calc
    2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    _ ≤ _ := Nat.mul_le_mul_left 2 (two_pow_le_bczGates n hn)

/-- The gate count does not depend on the word size. -/
theorem bczB2A_size_kIndependent : KIndependent fun n k => (bczB2A n k).size := by
  intro n k k'
  exact (bczB2A_size n k).trans (bczB2A_size n k').symm

/-- The number of declared random words does not depend on the word size. -/
theorem bczB2A_randCount_kIndependent : KIndependent fun n k => (bczB2A n k).randCount := by
  exact fun _ _ _ => rfl

/-- For at least one share the conversion keeps the secret (Bettale, Coron, Zeitoun, Theorem 1). -/
theorem bczB2A_implements (n k : ℕ) (hn : 1 ≤ n) :
    Implements ((bczB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := by
  obtain ⟨ds, t, d, et, _, _, ld, vt⟩ := BCZ.run_body n k
  intro x ρ j
  have h := congrArg List.sum (Word.output_list et ld x ρ j)
  rw [List.sum_ofFn, vt x ρ hn, Subsingleton.elim j 0] at h
  rw [Subsingleton.elim j 0]
  exact h

namespace BCZ

open Word

variable {n k : ℕ}

private abbrev inputSize (n : ℕ) := 1*n + bczRand n

private def padded (x : Fin 1 → Words n k) : Words (n+1) k :=
  fun j => if h : j.val < n then x 0 ⟨j.val,h⟩ else 0

private theorem top_ports (s : Word.State k (inputSize n))
    (hz : ∀ v, valAt s v (inputSize n) = 0)
    (x : Fin 1 → Words n k) (ρ : Words (bczRand n) k) :
    ports (n+1) s (shareIds n 0 ++ [inputSize n]) (inputs x ρ) = padded x := by
  funext i
  have hl : (shareIds n 0).length = n := by simp [shareIds]
  have hi : i.val < (shareIds n 0 ++ [inputSize n]).length := by simpa [hl] using i.isLt
  unfold ports padded
  rw [← List.getElem_eq_getD (h := hi)]
  split
  · rename_i hj
    rw [List.getElem_append_left (hl.symm ▸ hj)]
    simp only [shareIds, List.getElem_map, List.getElem_range]
    exact valAt_share s x ρ 0 ⟨i.val,hj⟩
  · have he : i.val = n := by omega
    rw [List.getElem_append_right (by omega)]
    simp [hl, he, hz]

private theorem top_masks (s : Word.State k (inputSize n)) (hs : s.nextRand = 0)
    (x : Fin 1 → Words n k) (ρ : Words (bczRand n) k) :
    masks (bczRand n) (randId 1 n 0) s (inputs x ρ) = ρ := by
  funext i
  unfold masks
  rw [hs]
  exact valAt_rand s x ρ i

/-- Convert a proof about identifiers to a proof about the program wires. -/
private theorem secure_ids (hn : 1 ≤ n) (t : Word.State k (inputSize n)) (ds : List WireId)
    (he : (bczB2ABody n k).run' = ([ds], t)) (hl : ds.length = n)
    (sim : ∀ P O : Finset WireId, (∀ i ∈ P, i < inputSize n + t.size) →
      (∀ i ∈ O, i ∈ ds) → P.card + O.card < n →
      ∃ S : Finset (Fin n), S.card ≤ P.card ∧
        ∀ x y : Fin 1 → Words n k, AgreeOn (fun _ => S) x y →
          ∃ d : Equiv.Perm (Words (bczRand n) k), ∀ ρ, ∀ i ∈ P ∪ O,
            valAt t (inputs x ρ) i = valAt t (inputs y (d ρ)) i) :
    IsSNI ((bczB2A n k).toGadget (wordInterp k)) (n-1) := by
  let c := bczB2A n k
  let G := c.toGadget (wordInterp k)
  let wid : Option (Wire c.inputCount c.size) → WireId := fun w => (w.map Wire.toId).getD 0
  let out : Fin 1 × Fin n → WireId := fun p => ds[p.2.val]'(hl.symm ▸ p.2.isLt)
  have wire (x : Fin 1 → Words n k) (ρ : Words (bczRand n) k)
      (w : Wire c.inputCount c.size) :
      G.wire (some w) x ρ = valAt t (inputs x ρ) (wid (some w)) := by
    have h := wire_val (o := n) (bczB2ABody n k) x ρ (Wire.toId
      (show Wire (1*n + bczRand n) (bczB2ABody n k).run'.2.size from w))
    rw [resolve_toId] at h
    exact h.trans (by change valAt (bczB2ABody n k).run'.2 _ (wid (some w)) = _; rw [he])
  have output (x : Fin 1 → Words n k) (ρ : Words (bczRand n) k) (p : Fin 1 × Fin n) :
      G.wire (G.out p.1 p.2) x ρ = valAt t (inputs x ρ) (out p) := by
    have hi : p.2.val < ds.length := hl.symm ▸ p.2.isLt
    have h := congrArg (fun l => l[p.2.val]?) (output_list he hl x ρ p.1)
    simp only [List.getElem?_ofFn, p.2.isLt, ↓reduceDIte, Fin.eta,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
    exact Option.some.inj h
  intro P O hp
  have hp' : (P.image wid).card + (O.image out).card < n :=
    Nat.lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le Finset.card_image_le) (by omega)
  have bound : ∀ i ∈ P.image wid, i < inputSize n + t.size := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
    cases w with
    | none => change 0 < inputSize n + t.size; unfold inputSize; omega
    | some w =>
      have hw : Wire.toId w < c.inputCount + c.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      have hs : c.size = t.size := congrArg (fun res => res.2.size) he
      exact hw.trans_eq (congrArg (c.inputCount + ·) hs)
  obtain ⟨S,hS,hs⟩ := sim _ _ bound (by
    intro i hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    exact List.getElem_mem (hl.symm ▸ p.2.isLt)) hp'
  refine ⟨fun _ => S, fun _ => hS.trans Finset.card_image_le, ?_⟩
  intro x y hxy
  obtain ⟨d,hd⟩ := hs x y hxy
  apply sameDist_of_equiv d
  intro ρ
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · have h := hd ρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem wid hw))
    change G.wire w.val y (d ρ) = G.wire w.val x ρ
    cases e : w.val with
    | none => rfl
    | some v =>
      rw [e] at h
      exact (wire y _ v).trans (h.symm.trans (wire x _ v).symm)
  · obtain ⟨p,hp,hw⟩ := Finset.mem_image.mp hw
    have h := hd ρ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem out hp))
    change G.wire w.val y (d ρ) = G.wire w.val x ρ
    rw [← hw]
    exact (output y _ p).trans (h.symm.trans (output x _ p).symm)

/-- Direct input probes consume one share each. The recursive call handles the other probes. -/
private theorem secure_top (n k : ℕ) (hn : 1 ≤ n)
    (sim : ∀ (s t : Word.State k (inputSize n)) (xs ds : List WireId),
      Valid s xs → xs.length = n+1 → randId 1 n 0 + s.nextRand + bczRand n ≤ inputSize n →
      bczCM (randId 1 n 0) n xs s = (ds,t) → ∀ P O : Finset WireId,
      (∀ i ∈ P, Region (randId 1 n 0) s t i) → (∀ i ∈ O, i ∈ ds) →
      P.card + O.card ≤ n → Simulation n (bczRand n) (randId 1 n 0) s t xs P O) :
    IsSNI ((bczB2A n k).toGadget (wordInterp k)) (n-1) := by
  let s := BuildState.empty (wordSignature k) (inputSize n)
  obtain ⟨u,eu,hu,vu⟩ := run_const s 0
  have us : u.size = 1 := hu.size
  have ur : u.nextRand = 0 := hu.rand
  let xs := shareIds n 0 ++ [inputSize n]
  have hx : Valid u xs := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact valid_shares u 0 (by decide) _ h
    · exact (List.mem_singleton.mp h).symm ▸ hu.last
  have hl : xs.length = n+1 := by simp [xs, shareIds]
  have hr : randId 1 n 0 + u.nextRand + bczRand n ≤ inputSize n := by rw [ur]; exact le_rfl
  obtain ⟨ds,t,d,et,ht,_,ld,_⟩ := run_cm u n xs hx hl hr
  have he : (bczB2ABody n k).run' = ([ds], t) := by
    change bczB2ABody n k s = _
    have ec : Word.const 0 s = (inputSize n,u) := eu
    unfold xs at et
    simp only [bczB2ABody, BuildM.bind_apply, BuildM.pure_apply, ec, et]
  apply secure_ids hn t ds he ld
  intro P O hp ho hlt
  let raw := P.filter (· < n)
  let internal := (P.filter (fun i => ¬ i < n)).erase (inputSize n)
  have sizes : raw.card + internal.card ≤ P.card :=
    (Nat.add_le_add_left Finset.card_erase_le raw.card).trans_eq
      (Finset.card_filter_add_card_filter_not (s := P) (· < n))
  have reg : ∀ j ∈ internal, Region (randId 1 n 0) u t j := by
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hm,hj'⟩ := Finset.mem_filter.mp hmem
    have hj'' := hp j hm
    unfold Region
    rw [us, ht.rand, ur]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · right
      simp only [randId, Nat.add_zero, Nat.zero_add, Nat.one_mul]
      exact ⟨Nat.le_of_not_gt hj', by simpa [inputSize] using h⟩
    · exact Or.inl ⟨h, hj''⟩
  have cost : internal.card + O.card < n := by omega
  obtain ⟨q,hq,solve⟩ := sim u t xs ds hx hl hr et internal O reg ho cost.le
  cases q with
  | none =>
    exact False.elim (Nat.ne_of_lt cost hq)
  | some S =>
    have hS : S.card ≤ internal.card := by simpa [Budget, cost] using hq
    let ids := raw ∪ S.image Fin.val
    let T := Finset.univ.filter (fun j : Fin n => j.val ∈ ids)
    have hc : T.card ≤ P.card := by
      rw [← Finset.card_image_of_injective T Fin.val_injective]
      have hsub : T.image Fin.val ⊆ ids := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add_left (Finset.card_image_le.trans hS) _).trans sizes))
    refine ⟨T,hc,?_⟩
    intro x y hagree
    have agree (j : Fin n) (hj : j.val ∈ ids) : x 0 j = y 0 j :=
      hagree 0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have hm : Match (some S) (padded x) (padded y) := by
      intro j hj
      unfold padded
      split
      · rename_i h
        exact agree ⟨j.val,h⟩ (Finset.mem_union_right _ (Finset.mem_image_of_mem Fin.val hj))
      · rfl
    obtain ⟨d,hd⟩ := solve _ _ hm
    refine ⟨d, fun ρ => ?_⟩
    have hi := hd (inputs x ρ) (inputs y (d ρ)) (top_ports u vu x ρ) (top_ports u vu y (d ρ))
      (by rw [top_masks u ur, top_masks u ur])
    intro i h
    rcases Finset.mem_union.mp h with h | h
    · by_cases hraw : i < n
      · let j : Fin n := ⟨i,hraw⟩
        have eq := agree j (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hraw⟩))
        have id : shareId n (0 : Fin 1) j = i := by simp [shareId, j]
        rw [← id]
        exact (valAt_share t x ρ 0 j).trans (eq.trans (valAt_share t y (d ρ) 0 j).symm)
      by_cases hz : i = inputSize n
      · subst i
        exact (ht.old _ _ hu.last).trans ((vu _).trans ((vu _).symm.trans
          (ht.old _ _ hu.last).symm))
      exact hi i (Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨hz,Finset.mem_filter.mpr ⟨h,hraw⟩⟩))
    · exact hi i (Finset.mem_union_right _ h)

end BCZ

/-- For at least one share the conversion is `(n - 1)`-SNI (Bettale, Coron, Zeitoun, Theorem 2). -/
theorem bczB2A_isSNI (n k : ℕ) (hn : 1 ≤ n) :
    IsSNI ((bczB2A n k).toGadget (wordInterp k)) (n - 1) := by
  exact BCZ.secure_top n k hn (fun s t xs ds => BCZ.simulate s t xs ds hn)

end Masking
