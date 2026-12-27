/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Transfer

/-!
# Simulators for the parts of the CGV14 circuits

Each lemma `sim_*` runs one part of a program and gives a simulator for it. The set `P` has the
probes in the part. The set `O` has the indices of the output shares that a later part uses.

* `Masking.CGV.sim_isw`: the ISW multiplication for `n` shares. If `|P| + |O| < n`, then the
  simulator needs at most `|P|` shares of each input.
* `Masking.CGV.sim_xorShares`, `Masking.CGV.sim_shlShares`: the linear layers. The simulator needs
  the shares in `O` and at most `|P|` other shares. There is no condition for `|P| + |O|`.
* `Masking.CGV.sim_reshare`: the sharing of one wire into `n + 1` shares. If `|P| + |O| < n + 1`,
  then the simulator needs the wire only if there is a probe in the part. The condition is
  necessary: the XOR of all the output shares is the value of the wire.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k N base n : ℕ} {z : WireId}

private theorem offset {a b c r j : ℕ} (hc : c = b + r) (h₁ : a + b ≤ j) (h₂ : j < a + c) :
    ∃ u : Fin r, j = a + b + u := ⟨⟨j - (a + b), by omega⟩, by simp; omega⟩

/-- A wire of a part is a new gate or a random value of the part. -/
theorem region_cases {s t : Word.State k N} {g r d : ℕ} (st : Step s t g r d) {j : WireId}
    (h : Region base s t j) : (N + s.size ≤ j ∧ j < N + t.size) ∨
      ∃ u : Fin r, j = base + s.nextRand + u.val :=
  h.imp id fun h => offset st.rand h.1 h.2

/-! ### The ISW multiplication -/

section Values

variable {X Y : ISW.Shares n k} {M M' : ℕ → ℕ → BitVec k} {q : ISW.Shift n k}

private theorem partial_xor (m q a b : BitVec k) :
    m ^^^ a ^^^ (m ^^^ q ^^^ b) = q ^^^ (a ^^^ b) := by
  calc
    _ = m ^^^ m ^^^ (q ^^^ (a ^^^ b)) := by ac_rfl
    _ = _ := by simp

private theorem full_xor (m q a b c d : BitVec k) :
    m ^^^ a ^^^ c ^^^ (m ^^^ q ^^^ b ^^^ d) = q ^^^ (a ^^^ b ^^^ (c ^^^ d)) := by
  calc
    _ = m ^^^ m ^^^ (q ^^^ (a ^^^ b ^^^ (c ^^^ d))) := by ac_rfl
    _ = _ := by simp

private theorem maskVal_diff {i j : Fin n} (h : M' i j = M i j ^^^ q i j) (m : ISW.Mode) :
    maskVal X M i j m ^^^ maskVal Y M' i j m = ISW.maskDiff X Y q i j m := by
  cases m <;> simp only [maskVal, ISW.maskDiff, ISW.cross, ISW.diff, h]
  · simp [← BitVec.xor_assoc]
  · exact partial_xor _ _ _ _
  · exact full_xor _ _ _ _ _ _

private theorem entry_diff (h : ∀ i j : Fin n, i < j → M' i j = M i j ^^^ q i j) (i j : Fin n) :
    entry X M i j ^^^ entry Y M' i j = ISW.entryDiff X Y q i j := by
  unfold entry ISW.entryDiff
  by_cases he : i = j
  · simp only [he, ↓reduceIte, ISW.diff]
  · by_cases hlt : i < j
    · simp only [he, hlt, ↓reduceIte, h i j hlt]
      simp [← BitVec.xor_assoc]
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm he)
      simp only [he, hlt, ↓reduceIte]
      exact maskVal_diff (h j i hlt') .full

private theorem agree_of_safe (h : ∀ i j : Fin n, i < j → M' i j = M i j ^^^ q i j)
    (tag : ISW.Tag n) (hs : ISW.Safe X Y q tag) : Agree X Y M M' tag := by
  cases tag with
  | row i =>
    exact ⟨hs.1, hs.2.1, fun j => BitVec.xor_eq_zero_iff.mp ((entry_diff h i j).trans (hs.2.2 j))⟩
  | product i j => exact BitVec.xor_eq_zero_iff.mp hs
  | masked i j m =>
    exact fun hij => BitVec.xor_eq_zero_iff.mp ((maskVal_diff (h i j hij) m).trans hs)

end Values

/-- The values of the pairs of input shares are known. -/
theorem pair_past {s : Word.State k N} {as bs : List WireId} (ha : Known base s as)
    (hb : Known base s bs) (la : as.length = n) (lb : bs.length = n) {x y : Words N k}
    (h : Past base s x y) : (pair s as bs x : ISW.Shares n k) = pair s as bs y := by
  funext u i
  unfold pair
  split
  · exact ha.read la h i
  · exact hb.read lb h i

/-- The ISW multiplication and its simulator. -/
theorem sim_isw (s : Word.State k N) (as bs : List WireId) (ha : Known base s as)
    (hb : Known base s bs) (la : as.length = n) (lb : bs.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, iswMulM base as bs s = (ys, t) ∧
      Step s t (iswGates n) (n * (n - 1) / 2) (n * n) ∧ Known base t ys ∧ ys.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ S T : Finset (Fin n), S.card ≤ P.card ∧ T.card ≤ P.card ∧
          Transfer base s t (n * (n - 1) / 2) (pick as S ∪ pick bs T) (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, hy, ly, vy, gate⟩ :=
    run_isw (base := base) s ha.valid hb.valid la lb hr
  have hlen := pairs_length n
  have room : base + t.nextRand ≤ N := by rw [ht.rand]; omega
  let r := n * (n - 1) / 2
  let ps := iswPairs n
  let M := pairMask base s ps
  let X (x : Words N k) : ISW.Shares n k := pair s as bs x
  have idx (i j : Fin n) (h : i < j) : ps.idxOf (i.val, j.val) < ps.length :=
    List.idxOf_lt_length_of_mem (ISW.mem_pairs.mpr ⟨h, j.isLt⟩)
  have mask_eq (x : Words N k) (i j : Fin n) (h : i < j) :
      M x i j = masks r base s x ⟨ps.idxOf (i.val, j.val), (idx i j h).trans_eq hlen⟩ := rfl
  have known : Known base t ys := by
    refine known_of_read hy ly fun x y hxy i => ?_
    have hm := past_masks ht room hxy
    have hX : X x = X y := pair_past ha hb la lb (hxy.mono ht)
    rw [vy, vy]
    refine congrArg xorSum (funext fun j => ?_)
    change entry (X x) (M x) i j = entry (X y) (M y) i j
    unfold entry
    rw [hX]
    split
    · rfl
    · rename_i hne
      split
      · rename_i hlt
        rw [mask_eq x i j hlt, mask_eq y i j hlt]
        exact congrFun hm _
      · rename_i hlt
        have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
        simp only [maskVal]
        rw [mask_eq x j i hlt', mask_eq y j i hlt', congrFun hm _]
  refine ⟨ys, t, et, ht, known, ly, fun P O hp hc => ?_⟩
  obtain ⟨f, hf⟩ := ISW.allocation n r hlen.symm
  have hfi (i j : Fin n) (h : i < j) :
      f ⟨ps.idxOf (i.val, j.val), (idx i j h).trans_eq hlen⟩ = (i, j) := by
    have e := hf ⟨ps.idxOf (i.val, j.val), (idx i j h).trans_eq hlen⟩ (ps.idxOf (i.val, j.val))
      (idx i j h) (Nat.zero_add _).symm
    rw [List.getElem_idxOf] at e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have classify (j : WireId) : ∃ tag : ISW.Tag n, j ∈ P → ∀ x y,
      Agree (X x) (X y) (M x) (M y) tag → valAt t x j = valAt t y j := by
    by_cases hj : j ∈ P
    · rcases region_cases ht (hp j hj) with ⟨h₁, h₂⟩ | ⟨⟨u, hu'⟩, rfl⟩
      · obtain ⟨tag, h⟩ := gate j h₁ h₂
        exact ⟨tag, fun _ => h⟩
      · have hu : u < ps.length := hu'.trans_eq hlen.symm
        have hmem := List.getElem_mem hu
        have hlt := ISW.mem_pairs.mp (show (ps[u].1, ps[u].2) ∈ iswPairs n from hmem)
        have hv : base + s.nextRand + u < N + s.size := by omega
        refine ⟨.masked ⟨_, hlt.1.trans hlt.2⟩ ⟨_, hlt.2⟩ .raw, fun _ x y h => ?_⟩
        have e (x : Words N k) : M x ps[u].1 ps[u].2 =
            valAt t x (base + s.nextRand + u) := by
          change valAt s x (base + s.nextRand + ps.idxOf ps[u]) = _
          rw [List.Nodup.idxOf_getElem (pairs_nodup n)]
          exact (ht.old _ _ hv).symm
        have h := h hlt.1
        simp only [maskVal] at h
        rw [← e x, ← e y]
        exact h
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
      exact ⟨.product ⟨0, hn⟩ ⟨0, hn⟩, fun h => (hj h).elim⟩
  choose tag htag using classify
  let Q := P.image tag
  have hQ : Q.card ≤ P.card := Finset.card_image_le
  refine ⟨Q.image (ISW.demand Q 0), Q.image (ISW.demand Q 1), Finset.card_image_le.trans hQ,
    Finset.card_image_le.trans hQ, ⟨_, _, ht⟩, room, fun j hj => ?_, fun a b hab => ?_⟩
  · rcases Finset.mem_union.mp hj with hj | hj
    · exact region_bound (hp j hj) room
    · exact hy j (pick_mem ly hj)
  have agree : AgreeOn (fun u => Q.image (ISW.demand Q u)) (X a) (X b) := by
    intro u i hi
    change (if u = 0 then _ else _) = (if u = 0 then _ else _)
    by_cases hu : u = 0
    · subst u
      exact hab _ (Finset.mem_union_left _ (mem_pick hi))
    · have hu' : u = 1 := by omega
      subst u
      exact hab _ (Finset.mem_union_right _ (mem_pick hi))
  obtain ⟨q, hq, hO⟩ := ISW.coupling Q O (by omega) (X a) (X b) agree
  refine ⟨ISW.shiftEquiv f q, fun x y hx hy' hxy => ?_⟩
  have eX : X x = X a := pair_past ha hb la lb hx
  have eY : X y = X b := pair_past ha hb la lb hy'
  have hM (i j : Fin n) (h : i < j) : M y i j = M x i j ^^^ q i j := by
    rw [mask_eq y i j h, mask_eq x i j h, hxy]
    change masks r base s x _ ^^^ q (f _).1 (f _).2 = _
    rw [hfi i j h]
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · refine htag j hj x y ?_
    rw [eX, eY]
    exact agree_of_safe hM _ (hq _ (Finset.mem_image_of_mem tag hj))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    change BCZ.read t ys x i = BCZ.read t ys y i
    rw [vy, vy]
    refine BitVec.xor_eq_zero_iff.mp ((xorSum_xor _ _).symm.trans (Eq.trans ?_ (hO i hi)))
    refine congrArg xorSum (funext fun j => ?_)
    change entry (X x) (M x) i j ^^^ entry (X y) (M y) i j = _
    rw [eX, eY]
    exact entry_diff hM i j

/-! ### The linear layers -/

/-- The share-wise XOR and its simulator. -/
theorem sim_xorShares (s : Word.State k N) (xs ys : List WireId) (hx : Known base s xs)
    (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand ≤ N) :
    ∃ zs t, xorSharesM xs ys s = (zs, t) ∧ Step s t n 0 0 ∧ Known base t zs ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L) ∪ pick ys (O ∪ L)) (P ∪ pick zs O) := by
  obtain ⟨zs, t, et, ht, hz, lz, vz, gate⟩ := run_xorShares s xs ys hx.valid hy.valid lx ly
  have room : base + t.nextRand ≤ N := by rw [ht.rand]; exact hr
  refine ⟨zs, t, et, ht, known_of_read hz lz fun x y hxy i => ?_, lz, fun P O hp => ?_⟩
  · rw [vz, vz, hx.read lx (hxy.mono ht), hy.read ly (hxy.mono ht)]
  have classify (j : WireId) : ∃ L : Finset (Fin n), L.card ≤ 1 ∧ (j ∈ P → ∃ i ∈ L, ∀ x y,
      BCZ.read s xs x i = BCZ.read s xs y i → BCZ.read s ys x i = BCZ.read s ys y i →
        valAt t x j = valAt t y j) := by
    by_cases hj : j ∈ P
    · rcases region_cases ht (hp j hj) with ⟨h₁, h₂⟩ | ⟨u, _⟩
      · obtain ⟨i, h⟩ := gate j h₁ h₂
        exact ⟨{i}, by simp, fun _ => ⟨i, by simp, h⟩⟩
      · exact u.elim0
    · exact ⟨∅, by simp, fun h => (hj h).elim⟩
  choose idx card hidx using classify
  refine ⟨P.biUnion idx, ?_, ?_⟩
  · exact (Finset.card_biUnion_le_card_mul P idx 1 fun j _ => card j).trans_eq (Nat.mul_one _)
  refine Transfer.deterministic ht hr (xs := xs ++ ys) ?_ ?_ ?_ ?_
  · intro j hj
    exact (List.mem_append.mp hj).elim (hx j) (hy j)
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact List.mem_append_left _ (pick_mem lx hj)
    · exact List.mem_append_right _ (pick_mem ly hj)
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact region_bound (hp j hj) room
    · exact hz j (pick_mem lz hj)
  · intro x y hxy j hj
    have share (i : Fin n) (hi : i ∈ O ∪ P.biUnion idx) :
        BCZ.read s xs x i = BCZ.read s xs y i ∧ BCZ.read s ys x i = BCZ.read s ys y i :=
      ⟨hxy _ (Finset.mem_union_left _ (mem_pick hi)),
        hxy _ (Finset.mem_union_right _ (mem_pick hi))⟩
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, h⟩ := hidx j hj
      have hs := share i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
      exact h x y hs.1 hs.2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hs := share i (Finset.mem_union_left _ hi)
      change BCZ.read t zs x i = BCZ.read t zs y i
      rw [vz, vz, hs.1, hs.2]

/-- One gate with one input for each share, and its simulator. -/
theorem sim_unary {f : WireId → BuildM (wordSignature k) N WireId} {g : BitVec k → BitVec k}
    (hf : Unary f g) (s : Word.State k N) (xs : List WireId) (hx : Known base s xs)
    (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ zs t, xs.mapM f s = (zs, t) ∧ Step s t n 0 0 ∧ Known base t zs ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L)) (P ∪ pick zs O) := by
  obtain ⟨zs, t, et, ht, hz, lz, vz, gate⟩ := run_unary hf s xs hx.valid lx
  have room : base + t.nextRand ≤ N := by rw [ht.rand]; exact hr
  refine ⟨zs, t, et, ht, known_of_read hz lz fun x y hxy i => ?_, lz, fun P O hp => ?_⟩
  · rw [vz, vz, hx.read lx (hxy.mono ht)]
  have classify (j : WireId) : ∃ L : Finset (Fin n), L.card ≤ 1 ∧ (j ∈ P → ∃ i ∈ L, ∀ x y,
      BCZ.read s xs x i = BCZ.read s xs y i → valAt t x j = valAt t y j) := by
    by_cases hj : j ∈ P
    · rcases region_cases ht (hp j hj) with ⟨h₁, h₂⟩ | ⟨u, _⟩
      · obtain ⟨i, h⟩ := gate j h₁ h₂
        exact ⟨{i}, by simp, fun _ => ⟨i, by simp, h⟩⟩
      · exact u.elim0
    · exact ⟨∅, by simp, fun h => (hj h).elim⟩
  choose idx card hidx using classify
  refine ⟨P.biUnion idx, ?_, ?_⟩
  · exact (Finset.card_biUnion_le_card_mul P idx 1 fun j _ => card j).trans_eq (Nat.mul_one _)
  refine Transfer.deterministic ht hr hx (fun j hj => pick_mem lx hj) ?_ ?_
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact region_bound (hp j hj) room
    · exact hz j (pick_mem lz hj)
  · intro x y hxy j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, h⟩ := hidx j hj
      exact h x y (hxy _ (mem_pick (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      change BCZ.read t zs x i = BCZ.read t zs y i
      have hs : BCZ.read s xs x i = BCZ.read s xs y i :=
        hxy _ (mem_pick (Finset.mem_union_left _ hi))
      rw [vz, vz, hs]

/-- The share-wise shift and its simulator. -/
theorem sim_shlShares (s : Word.State k N) (xs : List WireId) (hx : Known base s xs)
    (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ zs t, shlSharesM xs s = (zs, t) ∧ Step s t n 0 0 ∧ Known base t zs ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L)) (P ∪ pick zs O) :=
  sim_unary (unary_shl 1) s xs hx lx hr

/-! ### The sharing of one wire -/

/-- A permutation of the random values hides the wire if one output share is not visible. -/
private theorem hide (v w : BitVec k) (O : Finset (Fin (n + 1))) (hO : O.card < n + 1) :
    ∃ d : Equiv.Perm (Words n k), ∀ ρ,
      (∀ i : Fin n, i.castSucc ∈ O → d ρ i = ρ i) ∧
      (Fin.last n ∈ O → w ^^^ xorSum (d ρ) = v ^^^ xorSum ρ) := by
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show O.card < (Finset.univ : Finset (Fin (n + 1))).card by
      rwa [Finset.card_univ, Fintype.card_fin])
  cases l using Fin.lastCases with
  | last => exact ⟨Equiv.refl _, fun ρ => ⟨fun _ _ => rfl, fun h => (hl h).elim⟩⟩
  | cast l =>
    refine ⟨shift fun i => if i = l then v ^^^ w else 0, fun ρ => ⟨fun i hi => ?_, fun _ => ?_⟩⟩
    · have hne : i ≠ l := fun h => hl (h ▸ hi)
      rw [shift_apply, ite_eq_right hne]
      simp
    · rw [xorSum_shift, ISW.xorSum_single]
      calc
        _ = w ^^^ w ^^^ (v ^^^ xorSum ρ) := by ac_rfl
        _ = _ := by simp

/-- The sharing of one wire and its simulator. -/
theorem sim_reshare (s : Word.State k N) (a : WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (ha : Known base s [a]) (hr : base + s.nextRand + n ≤ N) :
    ∃ ys t, reshareM base z (n + 1) a s = (ys, t) ∧ Step s t (2 * n) n 0 ∧ Known base t ys ∧
      ys.length = n + 1 ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 →
          Transfer base s t n (if P = ∅ then ∅ else {a}) (P ∪ pick ys O) := by
  obtain ⟨hva, hka⟩ := ha a (by simp)
  obtain ⟨ys, t, et, ht, hy, ly, _, tr⟩ := run_reshare (base := base) (n := n) s a hz vz hva hr
  have room : base + t.nextRand ≤ N := by rw [ht.rand]; omega
  have front (x : Words N k) (i : Fin n) :
      BCZ.read s (List.replicate n z ++ [a]) x i = 0 := by
    rw [read_get _ _ _ _ (by simp), List.getElem_append_left (by simp),
      List.getElem_replicate]
    exact vz x
  have back (x : Words N k) : BCZ.read s (List.replicate n z ++ [a]) x n = valAt s x a := by
    rw [read_get _ _ _ _ (by simp), List.getElem_append_right (by simp)]
    simp
  have item (x : Words N k) (i : Fin n) : BCZ.read t ys x i = masks n base s x i := by
    rw [tr.item, front]
    simp
  have acc (x : Words N k) : BCZ.read t ys x n = valAt s x a ^^^ xorSum (masks n base s x) := by
    rw [tr.acc, back]
  -- The input wire and the random values determine all the wires of the part.
  have all (x y : Words N k) (h : valAt s x a = valAt s y a)
      (hm : masks n base s x = masks n base s y) (j : WireId) (hj : Region base s t j) :
      valAt t x j = valAt t y j := by
    rcases region_cases ht hj with ⟨h₁, h₂⟩ | ⟨u, rfl⟩
    · rcases tr.gate j h₁ h₂ with ⟨i, hg⟩ | hg
      · rw [hg, hg, front, front, hm]
      · refine hg x y ?_ hm
        rw [back, back]
        exact h
    · have hj : base + s.nextRand + u.val < N + s.size := by omega
      rw [ht.old _ _ hj, ht.old _ _ hj]
      exact congrFun hm u
  refine ⟨ys, t, et, ht, known_of_read hy ly fun x y hxy i => ?_, ly, fun P O hp hc => ?_⟩
  · have hm := past_masks ht room hxy
    cases i using Fin.lastCases with
    | cast i =>
      change BCZ.read t ys x i.val = BCZ.read t ys y i.val
      rw [item, item, hm]
    | last =>
      change BCZ.read t ys x n = BCZ.read t ys y n
      rw [acc, acc, hm, hka x y (hxy.mono ht)]
  refine ⟨⟨_, _, ht⟩, room, fun j hj => ?_, fun c d hcd => ?_⟩
  · rcases Finset.mem_union.mp hj with hj | hj
    · exact region_bound (hp j hj) room
    · exact hy j (pick_mem ly hj)
  by_cases hP : P = ∅
  · obtain ⟨p, hd⟩ := hide (valAt s c a) (valAt s d a) O (by omega)
    refine ⟨p, fun x y hx hy' hxy j hj => ?_⟩
    rw [hP, Finset.empty_union] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    cases i using Fin.lastCases with
    | cast i =>
      change BCZ.read t ys x i.val = BCZ.read t ys y i.val
      rw [item, item, hxy]
      exact ((hd _).1 i hi).symm
    | last =>
      change BCZ.read t ys x n = BCZ.read t ys y n
      rw [acc, acc, hxy, hka x c hx, hka y d hy']
      exact ((hd _).2 hi).symm
  · refine ⟨Equiv.refl _, fun x y hx hy' hxy j hj => ?_⟩
    have ev : valAt s x a = valAt s y a := by
      rw [hka x c hx, hka y d hy']
      exact hcd a (by simp [hP])
    have hm : masks n base s x = masks n base s y := hxy.symm
    rcases Finset.mem_union.mp hj with hj | hj
    · exact all x y ev hm j (hp j hj)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      cases i using Fin.lastCases with
      | cast i =>
        change BCZ.read t ys x i.val = BCZ.read t ys y i.val
        rw [item, item, hm]
      | last =>
        change BCZ.read t ys x n = BCZ.read t ys y n
        rw [acc, acc, hm, ev]

end Masking.CGV
