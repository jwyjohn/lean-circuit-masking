/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Values

/-!
# The conversion of Coron (CHES 2017): the refresh and the compression

Each lemma `run_*` runs one part of the program from a given state. It gives the output wires,
the cost, the values of the output wires, and a description of each new gate. The proof of
security uses the description of the gates.

* `Masking.Coron.run_refreshLast`: the refresh. The last share collects the random values.
* `Masking.Coron.run_compress`: the XOR of the last two shares.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word BCZ

variable {k N base n : ℕ}

/-! ### The refresh -/

/-- The values of the refreshed shares and a description of each gate of the refresh. -/
structure LastTrace (s t : Word.State k N) (base n : ℕ) (xs ys : List WireId) : Prop where
  item : ∀ x (i : Fin n), BCZ.read t ys x i = BCZ.read s xs x i ^^^ masks n base s x i
  acc : ∀ x, BCZ.read t ys x n = BCZ.read s xs x n ^^^ xorSum (masks n base s x)
  gate : ∀ j, N + s.size ≤ j → j < N + t.size →
    (∃ i : Fin n, ∀ x, valAt t x j = BCZ.read s xs x i ^^^ masks n base s x i) ∨
      ∀ x y, BCZ.read s xs x n = BCZ.read s xs y n → masks n base s x = masks n base s y →
        valAt t x j = valAt t y j

private def refreshStep (base : ℕ) (acc : List WireId × WireId) (x : WireId) :
    BuildM (wordSignature k) N (List WireId × WireId) := do
  let r ← freshRand base
  let y ← Word.xor x r
  let a ← Word.xor acc.2 r
  pure (acc.1 ++ [y], a)

private theorem refresh_fold (s : Word.State k N) (ys : List WireId) (a : WireId)
    (xs : List WireId) (ha : a < N + s.size) (hx : Valid s xs)
    (hr : base + s.nextRand + xs.length ≤ N) :
    ∃ zs b t, xs.foldlM (refreshStep base) (ys, a) s = ((ys ++ zs, b), t) ∧
      Step s t (2 * xs.length) xs.length 0 ∧ Valid t zs ∧ b < N + t.size ∧
      zs.length = xs.length ∧
      (∀ x i, i < xs.length →
        read t zs x i = read s xs x i ^^^ valAt s x (base + s.nextRand + i)) ∧
      (∀ x, valAt t x b = valAt s x a ^^^ xorSum (masks xs.length base s x)) ∧
      ∀ j, N + s.size ≤ j → j < N + t.size →
        (∃ i, i < xs.length ∧ ∀ x, valAt t x j =
          read s xs x i ^^^ valAt s x (base + s.nextRand + i)) ∨
        ∀ x y, valAt s x a = valAt s y a →
          masks xs.length base s x = masks xs.length base s y → valAt t x j = valAt t y j := by
  induction xs generalizing s a ys with
  | nil =>
    refine ⟨[], a, s, by simp [BuildM.pure_apply], Step.refl s, by simp [Valid], ha, rfl,
      by simp, fun x => ?_, fun _ h h' => False.elim (Nat.not_lt_of_ge h h')⟩
    simp [xorSum]
  | cons u us ih =>
    rw [List.length_cons] at hr
    obtain ⟨v, w, t, z, c, ev, ew, et, ht, hz, hc, gates, vt⟩ :=
      run_maskPair s (base := base) (by omega) (hx u (by simp)) ha
    have hus : Valid s us := fun j hj => hx j (by simp [hj])
    obtain ⟨zs, b, q, eq, hq, hzs, hb, len, item, acc, gate⟩ :=
      ih t (ys ++ [z]) c hc (ht.keep hus) (by rw [ht.rand]; omega)
    have next (x) (i : ℕ) (hi : i < us.length) :
        valAt t x (base + t.nextRand + i) = valAt s x (base + s.nextRand + (i + 1)) := by
      rw [ht.rand, show base + (s.nextRand + 1) + i = base + s.nextRand + (i + 1) by omega]
      exact ht.old _ _ (by omega)
    have tail (x) (i : ℕ) (hi : i < us.length) : read t us x i = read s (u :: us) x (i + 1) := by
      unfold BCZ.read
      rw [List.getD_cons_succ, ← List.getElem_eq_getD (h := hi), ht.old _ _ (hus.get i hi)]
    have hmask (x) : masks us.length base t x =
        fun i => masks (us.length + 1) base s x i.succ := funext fun i => next x i i.isLt
    refine ⟨z :: zs, b, q, ?_, (ht.trans hq).cast (by simp; omega) (by simp; omega) rfl,
      ?_, hb, by simp [len], ?_, fun x => ?_, ?_⟩
    · simp only [List.foldlM_cons, refreshStep, BuildM.bind_apply, BuildM.pure_apply,
        ev, ew, et, eq, List.append_assoc, List.singleton_append]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hq.valid hz
      · exact hzs j hj
    · intro x i hi
      cases i with
      | zero => exact (hq.old _ _ hz).trans (vt x).1
      | succ i =>
        have hi' : i < us.length := Nat.lt_of_succ_lt_succ hi
        rw [← tail x i hi', ← next x i hi', ← item x i hi']
        rfl
    · rw [acc, (vt x).2, hmask, List.length_cons, xorSum_succ, BitVec.xor_assoc]
      rfl
    · intro j hj hj'
      by_cases early : j < N + t.size
      · rcases gates j hj early with rfl | rfl
        · exact Or.inl ⟨0, by simp, fun x => (hq.old _ _ hz).trans (vt x).1⟩
        · refine Or.inr fun x y hxy hm => ?_
          rw [hq.old _ _ hc, hq.old _ _ hc, (vt x).2, (vt y).2, hxy]
          exact congrArg (valAt s y a ^^^ ·) (congrFun hm ⟨0, by simp⟩)
      · rcases gate j (by omega) hj' with ⟨i, hi, h⟩ | h
        · refine Or.inl ⟨i + 1, Nat.succ_lt_succ hi, fun x => ?_⟩
          rw [h x, tail x i hi, next x i hi]
        · refine Or.inr fun x y hxy hm => h x y ?_ ?_
          · rw [(vt x).2, (vt y).2, hxy]
            exact congrArg (valAt s y a ^^^ ·) (congrFun hm ⟨0, by simp⟩)
          · rw [hmask, hmask]
            exact funext fun i => congrFun hm i.succ

/-- Run the refresh of `n + 1` shares with `n` random values. -/
theorem run_refreshLast (s : Word.State k N) (xs : List WireId) (hx : Valid s xs)
    (hl : xs.length = n + 1) (hr : base + s.nextRand + n ≤ N) :
    ∃ ys t, refreshLastM base xs s = (ys, t) ∧ Step s t (2 * n) n 0 ∧ Valid t ys ∧
      ys.length = n + 1 ∧ (∀ x, total t ys x = total s xs x) ∧ LastTrace s t base n xs ys := by
  have hne : xs ≠ [] := by
    intro h
    simp [h] at hl
  obtain ⟨us, l, rfl⟩ : ∃ us l, xs = us ++ [l] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have len : us.length = n := by simpa using hl
  subst n
  have hu : Valid s us := fun j hj => hx j (by simp [hj])
  obtain ⟨zs, b, t, et, ht, hz, hb, lz, item, acc, gate⟩ :=
    refresh_fold s [] l us (hx l (by simp)) hu hr
  have front (x) (i : ℕ) (hi : i < us.length) : read s (us ++ [l]) x i = read s us x i := by
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := by simp; omega), List.getElem_append_left hi,
      ← List.getElem_eq_getD (h := hi)]
  have back (x) : read s (us ++ [l]) x us.length = valAt s x l := by
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := by simp), List.getElem_append_right le_rfl]
    simp
  have tr : LastTrace s t base us.length (us ++ [l]) (zs ++ [b]) := by
    refine ⟨fun x i => ?_, fun x => ?_, fun j hj hj' => ?_⟩
    · have hi : i.val < zs.length := i.isLt.trans_eq lz.symm
      rw [front x i i.isLt]
      refine Eq.trans ?_ (item x i i.isLt)
      unfold BCZ.read
      rw [← List.getElem_eq_getD (h := by simp; omega), List.getElem_append_left hi,
        ← List.getElem_eq_getD (h := hi)]
    · rw [back, ← acc]
      unfold BCZ.read
      rw [← List.getElem_eq_getD (h := by simp [lz]), List.getElem_append_right lz.le]
      simp [lz]
    · rcases gate j hj hj' with ⟨i, hi, h⟩ | h
      · refine Or.inl ⟨⟨i, hi⟩, fun x => ?_⟩
        rw [front x i hi]
        exact h x
      · refine Or.inr fun x y hxy hm => h x y ?_ hm
        rwa [back, back] at hxy
  refine ⟨zs ++ [b], t, ?_, ht, ?_, by simp [lz], fun x => ?_, tr⟩
  · rw [refreshLastM, List.getLast?_concat]
    simp only [List.dropLast_concat, BuildM.bind_apply, BuildM.pure_apply]
    unfold refreshStep at et
    rw [et]
    simp
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hz j h
    · exact (List.mem_singleton.mp h).symm ▸ hb
  · rw [total_eq t _ (n := us.length + 1) (by simp [lz]), total_eq s _ (n := us.length + 1)
      (by simp), xorSum_castSucc, xorSum_castSucc]
    have h₁ : (fun i : Fin us.length => ports (us.length + 1) t (zs ++ [b]) x i.castSucc) =
        fun i => ports (us.length + 1) s (us ++ [l]) x i.castSucc ^^^
          masks us.length base s x i := funext fun i => tr.item x i
    have h₂ : ports (us.length + 1) t (zs ++ [b]) x (Fin.last _) =
        ports (us.length + 1) s (us ++ [l]) x (Fin.last _) ^^^
          xorSum (masks us.length base s x) := tr.acc x
    rw [h₁, h₂, xorSum_xor]
    have cancel (a b c : BitVec k) : a ^^^ c ^^^ (b ^^^ c) = a ^^^ b := by
      calc
        _ = a ^^^ b ^^^ (c ^^^ c) := by ac_rfl
        _ = _ := by simp
    exact cancel _ _ _

/-! ### The compression -/

/-- Run the XOR of the last two shares. -/
theorem run_compress (s : Word.State k N) (ys : List WireId) (hy : Valid s ys)
    (hl : ys.length = n + 2) :
    ∃ zs t, compressM ys s = (zs, t) ∧ Step s t 1 0 0 ∧ Valid t zs ∧ zs.length = n + 1 ∧
      (∀ x, total t zs x = total s ys x) ∧
      (∀ x (i : Fin n), read t zs x i = read s ys x i) ∧
      (∀ x, read t zs x n = read s ys x n ^^^ read s ys x (n + 1)) ∧
      ∀ x, valAt t x (N + s.size) = read s ys x n ^^^ read s ys x (n + 1) := by
  have h₁ : n < ys.length := by omega
  have h₂ : n + 1 < ys.length := by omega
  obtain ⟨t, et, ht, vt⟩ := run_xor s (hy.get _ h₁) (hy.get _ h₂)
  have hv (x) : valAt t x (N + s.size) = read s ys x n ^^^ read s ys x (n + 1) := by
    rw [vt]
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := h₁), ← List.getElem_eq_getD (h := h₂)]
  have hs : Valid s (ys.take n) := fun j hj => hy j (List.mem_of_mem_take hj)
  have lt : (ys.take n).length = n := by simp [hl]
  refine ⟨ys.take n ++ [N + s.size], t, ?_, ht, ?_, by simp [hl], fun x => ?_, fun x i => ?_,
    fun x => ?_, hv⟩
  · simp only [compressM, hl, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
      BuildM.bind_apply, BuildM.pure_apply, BuildM.getWire_eq _ _ _ h₁,
      BuildM.getWire_eq _ _ _ h₂, et]
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact ht.keep hs j h
    · exact (List.mem_singleton.mp h).symm ▸ ht.last
  · have e := List.take_append_drop n ys
    rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂,
      List.drop_eq_nil_of_le (by omega)] at e
    conv_rhs => rw [← e]
    rw [total_append, total_append, total_keep ht hs]
    simp [total, vt]
  · have hi : i.val < (ys.take n).length := i.isLt.trans_eq lt.symm
    have hi' : i.val < ys.length := by omega
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := by simp; omega), List.getElem_append_left hi,
      List.getElem_take, ← List.getElem_eq_getD (h := hi'), ht.old _ _ (hy.get _ hi')]
  · rw [← hv]
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := by simp [hl]), List.getElem_append_right lt.le]
    simp [lt]

end Masking.Coron
