/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Width
public import Masking.Explore.PINIModQ.A2B

/-!
# Exact correctness domain of the modular fold

The word expression describes every execution. Its value on a list of
zeros detects the open gap between the sign bound and the word modulus.
-/

@[expose] public section

namespace Masking.PINIModQ
open Word BCZ CGV Coron

variable {k n q N base z : ℕ}

/-- Apply the sign test to each internal sum of the right fold. -/
def wordFold (q : ℕ) : List (BitVec k) → BitVec k
  | [] => 0
  | [x] => x
  | x :: y :: xs => conditionalSub q (x + wordFold q (y :: xs))

private theorem fold_value (q : ℕ) (s : Word.State k N) (a : WireId) (as : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0) (ha : Known base s (a :: as))
    (room : base + s.nextRand + foldRand (n+1) k as.length ≤ N) :
    ∃ ys t, foldM base z (n+1) q a as s = (ys,t) ∧ ys.length = n+1 ∧
      ∀ x, total t ys x = wordFold q ((a :: as).map (valAt s x)) := by
  induction as generalizing a s with
  | nil =>
    simp [foldRand] at room
    obtain ⟨ys,t,e,_,_,l,v,_⟩ := run_reshare s a hz vz (ha.valid a (by simp)) room
    exact ⟨ys,t,e,l,v⟩
  | cons b bs ih =>
    have rest : Known base s (b :: bs) := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have head : Known base s [a] := fun j hj => ha j (by simp [List.mem_singleton.mp hj])
    have budget : base + s.nextRand + n + foldRand (n+1) k bs.length +
        (prefixRand (n+1) k + reduceRand (n+1) k) ≤ N := by
      simp only [foldRand, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul] at room ⊢
      omega
    obtain ⟨xs,u,eu,hu,ku,lu,_⟩ := sim_reshare (n := n) s a hz vz head (by omega)
    obtain ⟨_,_,er,_,_,_,va,_⟩ := run_reshare (n := n) (base := base) s a hz vz
      (head.valid a (by simp)) (by omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eu.symm.trans er)
    have vu := fun x => (hu.old x _ hz).trans (vz x)
    have space : base + u.nextRand + foldRand (n+1) k bs.length ≤ N := by rw [hu.rand]; omega
    obtain ⟨ys,v,ev,lv,vb⟩ := ih u b (hu.valid hz) vu (rest.keep hu) space
    obtain ⟨_,_,_,e,hv,kv,_⟩ := fold_transfer q u b bs (hu.valid hz) vu (rest.keep hu) space
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ev.symm.trans e)
    have h := hu.trans hv
    obtain ⟨ws,w,_,ew,_,_,lw,vw,_⟩ := combine_transfer q v xs ys (h.valid hz)
      (fun x => (h.old x _ hz).trans (vz x)) (ku.keep hv) kv lu lv (by rw [h.rand]; omega)
    refine ⟨ws,w,(bind_run eu).trans ((bind_run ev).trans ew),lw,fun x => ?_⟩
    rw [vw x (by omega),total_keep hv ku.valid,va,vb,hu.map rest.valid]
    rfl

/-- The decoded word of the conversion at arbitrary modulus and width. -/
theorem a2bQ_raw (n k q : ℕ) (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k)
    (i : Fin 1) :
    xorSum (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i) = wordFold q (List.ofFn (x 0)) := by
  cases n with
  | zero => simp [wordFold]
  | succ n =>
    change Words (foldRand (n+1) k n) k at ρ
    let s := BuildState.empty (wordSignature k) (1 * (n+1) + foldRand (n+1) k n)
    obtain ⟨u,eu,hu,vu⟩ := run_const s 0
    obtain ⟨a,as,h⟩ : ∃ a as, shareIds (n+1) 0 = a :: as := by
      simp [shareIds,List.range_succ_eq_map]
    have l : as.length = n := by simpa [shareIds] using (congrArg List.length h).symm
    have ins := known_shares u 0 (by decide)
    rw [h] at ins
    obtain ⟨ys,t,et,ly,vt⟩ := fold_value (n := n) q u a as hu.last vu ins
      (by rw [l,hu.rand]; exact le_rfl)
    have body : (a2bQBody (n+1) k q).run' = ([ys],t) := by
      refine (bind_run eu).trans ?_
      rw [h, convertM, l]
      exact bind_run et
    rw [← h] at vt
    unfold a2bQ xorSum
    rw [output_list body ly x ρ i, ← map_shares u x ρ 0]
    exact vt _

private theorem wordFold_full (xs : List (BitVec k)) : wordFold (2^k) xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [wordFold]
    | cons b bs => rw [wordFold, conditionalSub_word, ih, List.sum_cons (a := a)]

/-- For `2^k < 2*q` and `q < 2^k`, the all-zero tuple of length at
least two gives a positive result on every tape. -/
theorem a2bQ_zero_positive (m : ℕ) (small : q < 2 ^ k) (large : 2 ^ k < 2*q)
    (ρ : Words (a2bQ (m+2) k q).randCount k) (i : Fin 1) :
    0 < (xorSum (((a2bQ (m+2) k q).toGadget (wordInterp k)).output
      (fun _ _ => 0) ρ i)).toNat := by
  have low (l : ℕ) : (wordFold q (0 :: List.replicate l (0 : BitVec k))).toNat < q := by
    induction l with
    | zero => change 0 < q; omega
    | succ l ih =>
      rw [List.replicate_succ,wordFold,zero_add]
      exact (conditionalSub_gap small large _ ih).2
  rw [a2bQ_raw,List.ofFn_const,List.replicate_succ,List.replicate_succ,wordFold,zero_add]
  exact (conditionalSub_gap small large _ (low m)).1

/-- Exact natural correctness criterion over all canonical inputs and all tapes. -/
theorem a2bQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorSum (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    by_cases small : q < 2 ^ k
    · have pos := a2bQ_zero_positive m small bad.2.2.1 (fun _ => 0) 0
      rw [h (fun _ _ => 0) _ _ (fun _ => hq)] at pos
      simp at pos
    have hk := Nat.one_lt_two_pow bad.2.1
    have over : 2 ^ k < q := by omega
    let x : Fin 1 → Words (m+2) k := fun _ =>
      Fin.cons (BitVec.ofNat k 1) (Fin.cons (BitVec.ofNat k (2^k-1)) (fun _ => 0))
    have bound := (xorSum (((a2bQ (m+2) k q).toGadget (wordInterp k)).output
      x (fun _ => 0) 0)).isLt
    rw [h _ _ _ (fun j => (x 0 j).isLt.trans over),Fin.sum_univ_succ,Fin.sum_univ_succ] at bound
    simp only [x,Fin.cons_zero,Fin.cons_succ,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (show 2^k-1 < 2^k by omega),show (0 : BitVec k).toNat = 0 from rfl,
      Finset.sum_const_zero,
      add_zero, Nat.add_sub_of_le (show 1 ≤ 2^k by omega), Nat.mod_eq_of_lt over] at bound
    omega
  · rintro (small | rfl | fit | rfl) x ρ i hx
    · rw [a2bQ_raw]
      rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
      · simp [wordFold]
      · simp [List.ofFn_succ,wordFold,Nat.mod_eq_of_lt (hx 0)]
    · have z (w : BitVec 0) : w.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ w.isLt)
      simp only [z,Finset.sum_const_zero,Nat.zero_mod]
    · exact a2bQ_toNat n k q hq fit x ρ i hx
    · rw [a2bQ_raw,wordFold_full,List.sum_ofFn,toNat_sum_words]

end Masking.PINIModQ
