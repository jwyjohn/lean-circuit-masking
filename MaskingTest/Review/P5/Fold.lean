/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.A2B
import Masking.LowerBounds.AndCount.Words
import Masking.Tools.FastCheck.Circuit

/-! # Value of the arithmetic conversion without width or residue assumptions -/

open Masking Masking.PINIModQ Masking.Word Masking.BCZ Masking.Coron Masking.CGV

namespace MaskingTest.Review.P5

variable {n k q N base z : ℕ}

#guard [2,3,4,5].all fun m => [5,6,7].all fun p =>
  let c := a2bQ m 3 p
  let row := FastCheck.execute c (wordInterp 3) (fun _ _ => 0) (fun j => BitVec.ofNat 3 j.val)
  let s := (xorSum fun i => row.read (c.out 0 i)).toNat
  0 < s && s < p

/-- Right associated word addition with one sign test at each internal sum. -/
def rawSum (q : ℕ) : List (BitVec k) → BitVec k
  | [] => 0
  | [a] => a
  | a :: b :: xs => conditionalSub q (a + rawSum q (b :: xs))

private theorem decode_fold (s : Word.State k N) (a : WireId) (rest : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s (a :: rest))
    (hr : base + s.nextRand + foldRand (n + 1) k rest.length ≤ N)
    {ys t} (e : PINIModQ.foldM base z (n + 1) q a rest s = (ys,t)) (x : Fin N → BitVec k) :
    total t ys x = rawSum q ((a :: rest).map (valAt s x)) := by
  induction rest generalizing a s ys t with
  | nil =>
    simp only [List.length_nil, foldRand, Nat.add_sub_cancel, Nat.zero_mul, Nat.add_zero] at hr
    obtain ⟨_, _, el, _, _, _, val, _⟩ := run_reshare s a hz vz (hx.valid a (by simp)) hr
    rw [PINIModQ.foldM, el] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact val x
  | cons b tail ih =>
    have budget : foldRand (n + 1) k (b :: tail).length =
        n + foldRand (n + 1) k tail.length +
          (prefixRand (n + 1) k + reduceRand (n + 1) k) := by
      simp only [foldRand, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul]
      omega
    rw [budget] at hr
    have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
    have hb : Known base s (b :: tail) := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    obtain ⟨us, u, eu, hu, ku, lu, _⟩ := sim_reshare (n := n) s a hz vz ha (by omega)
    obtain ⟨_, _, el, _, _, _, va, _⟩ :=
      run_reshare (base := base) (n := n) s a hz vz (ha.valid a (by simp)) (by omega)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eu.symm.trans el)
    have vu := fun x => (hu.old x _ hz).trans (vz x)
    have room : base + u.nextRand + foldRand (n + 1) k tail.length ≤ N := by rw [hu.rand]; omega
    obtain ⟨vs, v, _, ev, hv, kv, lv, _⟩ :=
      fold_transfer q u b tail (hu.valid hz) vu (hb.keep hu) room
    have vr := ih u b (hu.valid hz) vu (hb.keep hu) room ev
    have h := hu.trans hv
    obtain ⟨ws, w, _, ew, _, _, _, vw, _⟩ :=
      combine_transfer q v us vs (h.valid hz) (fun i => (h.old _ _ hz).trans (vz i))
        (ku.keep hv) kv lu lv (by rw [h.rand]; omega)
    have evw : PINIModQ.foldM base z (n + 1) q a (b :: tail) s = (ws,w) := by
      rw [PINIModQ.foldM]
      exact (bind_run eu).trans ((bind_run ev).trans ew)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.symm.trans evw)
    rw [hu.map hb.valid] at vr
    rw [vw x (by omega), total_keep hv ku.valid, va, vr]
    rfl

/-- On every tape the actual output decodes to the word fold at every modulus. -/
theorem a2bQ_raw (n k q : ℕ) (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k)
    (i : Fin 1) :
    xorSum (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i) = rawSum q (List.ofFn (x 0)) := by
  cases n with
  | zero => simp [rawSum]
  | succ n =>
    change Words (foldRand (n + 1) k n) k at ρ
    let s := BuildState.empty (wordSignature k) (1 * (n + 1) + foldRand (n + 1) k n)
    obtain ⟨u, eu, hu, vu⟩ := run_const s 0
    obtain ⟨a, rest, hs⟩ : ∃ a rest, shareIds (n + 1) 0 = a :: rest := by
      simp [shareIds, List.range_succ_eq_map]
    have hl : rest.length = n := by simpa [shareIds] using (congrArg List.length hs).symm
    have hx := known_shares u 0 (by decide)
    rw [hs] at hx
    have hr : randId 1 (n + 1) 0 + u.nextRand + foldRand (n + 1) k rest.length ≤
        1 * (n + 1) + foldRand (n + 1) k n := by rw [hl, hu.rand]; exact le_rfl
    obtain ⟨ys, t, _, et, _, _, ly, _⟩ := fold_transfer q u a rest hu.last vu hx hr
    have value := decode_fold u a rest hu.last vu hx hr et (inputs x ρ)
    rw [← hs] at value
    have start : (a2bQBody (n + 1) k q).run' = (do
        let ds ← convertM (randId 1 (n + 1) 0) (1 * (n + 1) + foldRand (n + 1) k n) q
          (shareIds (n + 1) 0)
        pure [ds]) u := bind_run eu
    rw [hs, convertM, hl] at start
    have body : (a2bQBody (n + 1) k q).run' = ([ys], t) := start.trans (bind_run et)
    unfold xorSum a2bQ
    rw [output_list body ly x ρ i, ← map_shares u x ρ 0]
    exact value

private theorem positive_step (fit : q < 2 ^ k) (over : 2 ^ k < 2 * q)
    (a : BitVec k) (ha : a.toNat < q) :
    0 < (conditionalSub q a).toNat ∧ (conditionalSub q a).toNat < q := by
  have v : (BitVec.ofNat k q).toNat = q := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt fit)
  have d := BitVec.toNat_sub_of_lt (show a < BitVec.ofNat k q by rw [BitVec.lt_def, v]; exact ha)
  rw [v] at d
  unfold conditionalSub
  dsimp only
  split
  · rename_i sign
    rw [BitVec.msb_eq_true_iff_two_mul_ge] at sign
    omega
  · rename_i sign
    rw [BitVec.msb_eq_true_iff_two_mul_ge] at sign
    omega

/-- Every all-zero input gives a positive output on every tape in the open gap. -/
theorem a2bQ_zero_positive (n : ℕ) (fit : q < 2 ^ k) (over : 2 ^ k < 2 * q)
    (ρ : Words (a2bQ (n + 2) k q).randCount k) (i : Fin 1) :
    0 < (xorSum (((a2bQ (n + 2) k q).toGadget (wordInterp k)).output
      (fun _ _ => 0) ρ i)).toNat := by
  have low (m : ℕ) :
      (rawSum q (List.replicate (m + 1) (0 : BitVec k))).toNat < q := by
    induction m with
    | zero =>
      change 0 < q
      omega
    | succ m ih =>
      rw [List.replicate_succ] at ih
      rw [List.replicate_succ, List.replicate_succ, rawSum, zero_add]
      exact (positive_step fit over _ ih).2
  have h := low n
  rw [List.replicate_succ] at h
  rw [a2bQ_raw, List.ofFn_const, List.replicate_succ, List.replicate_succ, rawSum, zero_add]
  exact (positive_step fit over _ h).1

private theorem full (xs : List (BitVec k)) : rawSum (2 ^ k) xs = xs.sum := by
  have zero : BitVec.ofNat k (2 ^ k) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_self]
    rfl
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [rawSum]
    | cons b bs => rw [rawSum, ih, List.sum_cons]; simp [conditionalSub, zero]

/-- Exact criterion for natural residue correctness on all canonical sharings. -/
theorem a2bQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorSum (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    by_cases fit : q < 2 ^ k
    · have e := h (fun _ _ => 0) (fun _ => 0) 0 (fun _ => hq)
      have p := a2bQ_zero_positive m fit bad.2.2.1 (fun _ => 0) 0
      rw [e] at p
      simp at p
    have over : 2 ^ k < q := by omega
    have hk := Nat.one_lt_two_pow bad.2.1
    let x : Fin 1 → Words (m + 2) k := fun _ =>
      Fin.cons (BitVec.ofNat k (2 ^ k - 1)) (Fin.cons (BitVec.ofNat k 1) (fun _ => 0))
    have e := h x (fun _ => 0) 0 (fun j => (x 0 j).isLt.trans over)
    have p := (xorSum (((a2bQ (m + 2) k q).toGadget (wordInterp k)).output x (fun _ => 0) 0)).isLt
    rw [e, Fin.sum_univ_succ, Fin.sum_univ_succ] at p
    simp only [x, Fin.cons_zero, Fin.cons_succ, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.mod_eq_of_lt hk,
      show (0 : BitVec k).toNat = 0 from rfl, Finset.sum_const_zero, add_zero,
      Nat.sub_add_cancel (show 1 ≤ 2 ^ k by omega), Nat.mod_eq_of_lt over] at p
    exact lt_irrefl _ p
  · rintro (small | rfl | fit | rfl) x ρ i hx
    · rw [a2bQ_raw]
      interval_cases n
      · simp [rawSum]
      · simp [List.ofFn_succ, rawSum, Nat.mod_eq_of_lt (hx 0)]
    · have z : ∀ a : BitVec 0, a.toNat = 0 := fun a => Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ a.isLt)
      simp only [z, Finset.sum_const_zero, Nat.zero_mod]
    · exact a2bQ_toNat n k q hq fit x ρ i hx
    · rw [a2bQ_raw, full, List.sum_ofFn, toNat_sum_words]

end MaskingTest.Review.P5
