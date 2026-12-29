/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Compact

/-!
# Simulation of pair masks in the surrounding program

Each internal probe reserves one row. A gate reserves its own row and
a random port reserves its first endpoint. For regional probes with
`P.card + O.card < n`, a row outside the reserved rows and requested
outputs exists. This row permits a change of masks that matches
all requested outputs. The change fixes every reserved row.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits Word BCZ Coron CGV

variable {n k N base : ℕ}

namespace Row

private abbrev count (n : ℕ) := n * (n - 1) / 2

private theorem offset_lt (i j : Fin n) (h : i ≠ j) :
    pairOffset n i j < count n := by
  rw [count, ← pairs_length, pairOffset]
  apply List.idxOf_lt_length_of_mem
  apply ISW.mem_pairs.mpr
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  exact ⟨by omega, max_lt i.isLt j.isLt⟩

private def matrix (ρ : Words (count n) k) (i j : Fin n) : BitVec k :=
  if h : i = j then 0 else ρ ⟨pairOffset n i j, offset_lt i j h⟩

private theorem symmetric (ρ : Words (count n) k) (i j : Fin n) :
    matrix ρ i j = matrix ρ j i := by
  by_cases e : i = j
  · subst j; rfl
  simp only [matrix, e, Ne.symm e, ↓reduceDIte]
  apply congrArg ρ
  exact Fin.ext (by simp only [pairOffset, min_comm i.val j.val, max_comm i.val j.val])

private theorem rows (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand + count n ≤ N) :
    ∃ ys t, rowRefreshM base xs s = (ys, t) ∧ Step s t (n * (n - 1)) (count n) 0 ∧
      Valid t ys ∧ ys.length = n ∧
      (∀ x (i : Fin n), BCZ.read t ys x i = BCZ.read s xs x i ^^^
        xorSum (matrix (masks (count n) base s x) i)) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∃ i : Fin n, ∀ x y,
        BCZ.read s xs x i = BCZ.read s xs y i →
        matrix (masks (count n) base s x) i = matrix (masks (count n) base s y) i →
        valAt t x w = valAt t y w := by
  let u : Word.State k N := {s with nextRand := s.nextRand + count n}
  have hu : Step s u 0 (count n) 0 := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  let M (x) := matrix (n := n) (masks (count n) base s x)
  let v (x : Words N k) (i : ℕ) :=
    if h : i < n then BCZ.read s xs x i ^^^ xorSum (M x ⟨i, h⟩) else 0
  let W (i : ℕ) (x y : Words N k) := ∀ h : i < n,
    BCZ.read s xs x i = BCZ.read s xs y i ∧
      M x ⟨i, h⟩ = M y ⟨i, h⟩
  let row := refreshRowM (k := k) (N := N) n (base + s.nextRand) xs
  have run : ∀ i ∈ List.range n, ∀ q g d, Step u q g 0 d →
      ∃ b t, row i q = (b, t) ∧ Step q t (n - 1) 0 0 ∧ b < N + t.size ∧
        (∀ x, valAt t x b = v x i) ∧ ∀ w, N + q.size ≤ w → w < N + t.size →
          ∀ x y, W i x y → valAt t x w = valAt t y w := by
    intro i hi q g d hq
    have hin := List.mem_range.mp hi
    let a : Fin n := ⟨i, hin⟩
    let js := (List.range n).filter (· ≠ i)
    let idAt (j : ℕ) := base + s.nextRand + pairOffset n i j
    have len : js.length = n - 1 := by
      have h := List.length_erase_of_mem hi
      rw [List.nodup_range.erase_eq_filter, List.length_range] at h
      simpa [js, bne_eq, Bool.beq_eq_decide_eq] using h
    have mem (j) (hj : j ∈ js) : j < n ∧ i ≠ j := by
      simp [js] at hj
      exact ⟨hj.1, Ne.symm hj.2⟩
    have valid (j) (hj : j ∈ js) : idAt j < N + s.size := by
      have h := offset_lt a ⟨j, (mem j hj).1⟩ (fun e => (mem j hj).2 (congrArg Fin.val e))
      exact (Nat.add_lt_add_left h _).trans_le (hr.trans (Nat.le_add_right _ _))
    have hv : Valid s (js.map idAt) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact valid j hj
    have hsq := hu.trans hq
    have entry (x) (j) (hj : j ∈ js) : valAt q x (idAt j) = M x a ⟨j, (mem j hj).1⟩ := by
      have ne : a ≠ ⟨j, (mem j hj).1⟩ := fun e => (mem j hj).2 (congrArg Fin.val e)
      rw [hsq.old _ _ (valid j hj)]
      simp only [M, matrix, ne, ↓reduceDIte]
      rfl
    have ha := read_valid hx.valid lx a
    obtain ⟨b, t, et, ht, hb, vt, wt⟩ :=
      run_foldGates q _ _ (hsq.valid ha) (hsq.keep hv)
    refine ⟨b, t, (bind_run (get_wire q xs lx a)).trans et,
      ht.cast (by rw [List.length_map, len]) rfl rfl, hb, fun x => ?_, ?_⟩
    · let f (j : ℕ) := if h : j < n then M x a ⟨j, h⟩ else 0
      have hf : M x a = fun j : Fin n => f j.val := by funext j; simp [f]
      have hfi : f i = 0 := by simp [f, hin, M, matrix, a]
      have hm : (js.map idAt).map (valAt q x) = js.map f := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        exact (entry x j hj).trans (by simp [f, (mem j hj).1])
      simp only [v, hin, ↓reduceDIte]
      rw [vt, hsq.old _ _ ha, hm, hf, ISW.xor_row f i hin, hfi]
      simp [BCZ.read, a, js]
    · intro w hw hw' x y hxy
      refine wt w hw hw' x y ?_ (fun b hb => ?_)
      · rw [hsq.old _ _ ha, hsq.old _ _ ha]
        exact (hxy hin).1
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        rw [entry x j hj, entry y j hj]
        exact congrFun (hxy hin).2 _
  obtain ⟨ys, t, et, ht, hy, ly, vy, wy⟩ :=
    run_mapGates u (List.range n) row (n - 1) 0 v W run
  have ly' : ys.length = n := by simpa using ly
  refine ⟨ys, t, ?_, (hu.trans ht).cast (by simp) rfl (by simp), hy, ly',
    fun x i => ?_, fun w hw hw' => ?_⟩
  · unfold rowRefreshM
    rw [lx]
    exact et
  · have h := congrArg (fun l => l[i.val]?) (vy x)
    have hi : i.val < ys.length := i.isLt.trans_eq ly'.symm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_range i.isLt, v, i.isLt, ↓reduceDIte, Fin.eta, Option.some.injEq] at h
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := hi)]
    exact h
  · obtain ⟨i, hi, h⟩ := wy w hw hw'
    exact ⟨⟨i, List.mem_range.mp hi⟩, fun x y ha hb => h x y fun _ => ⟨ha, hb⟩⟩

private def adjust (p : Fin n) (δ : Words n k) (i j : Fin n) : BitVec k :=
  if i = p then δ j else if j = p then δ i else 0

private theorem shifted_row {f : ISW.Alloc n (count n)}
    (hf : ISW.Assigned f 0 (iswPairs n)) (p : Fin n) (δ : Words n k)
    (ρ : Words (count n) k) (i : Fin n) (hi : i ≠ p) :
    matrix (ISW.shiftEquiv f (adjust p δ) ρ) i =
      fun j => matrix ρ i j ^^^ (if j = p then δ i else 0) := by
  let σ := ISW.shiftEquiv f (adjust p δ) ρ
  have upper (a b : Fin n) (hab : a < b) :
      matrix σ a b = matrix ρ a b ^^^ adjust p δ a b := by
    let u : Fin (count n) := ⟨pairOffset n a b, offset_lt a b hab.ne⟩
    have mem : (a.val, b.val) ∈ iswPairs n := ISW.mem_pairs.mpr ⟨hab, b.isLt⟩
    have hl : u.val < (iswPairs n).length := u.isLt.trans_eq (pairs_length n).symm
    have e := hf u u.val hl (Nat.zero_add _).symm
    have he : (iswPairs n)[u.val] = (a.val, b.val) := by
      simp only [u, pairOffset, min_eq_left (show a.val ≤ b.val from hab.le),
        max_eq_right (show a.val ≤ b.val from hab.le)]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
    rw [he] at e
    have hu : f u = (a, b) := Prod.ext (Fin.ext (congrArg Prod.fst e))
      (Fin.ext (congrArg Prod.snd e))
    simp only [matrix, hab.ne, ↓reduceDIte]
    change ρ u ^^^ adjust p δ (f u).1 (f u).2 = ρ u ^^^ adjust p δ a b
    rw [hu]
  funext j
  rcases lt_trichotomy i j with h | rfl | h
  · exact (upper i j h).trans (by simp [adjust, hi])
  · simp [matrix, hi]
  · rw [symmetric _ i j, upper j i h, symmetric ρ j i]
    simp [adjust, hi]

private theorem simulate (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand + count n ≤ N) :
    ∃ ys t, rowRefreshM base xs s = (ys, t) ∧ Step s t (n * (n - 1)) (count n) 0 ∧
      Known base t ys ∧ ys.length = n ∧ (∀ x, total t ys x = total s xs x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (count n) (pick xs A) (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, hy, ly, out, gate⟩ := rows s xs hx lx hr
  have room : base + t.nextRand ≤ N := by rw [ht.rand]; omega
  have known : Known base t ys := by
    refine known_of_read hy ly fun x y h i => ?_
    rw [out, out, hx.read lx (h.mono ht), past_masks ht room h]
  refine ⟨ys, t, et, ht, known, ly, fun x => ?_, fun P O hP hc => ?_⟩
  · have zero := ISW.xorSum_symmetric (matrix (n := n) (masks (count n) base s x))
      (fun i => by simp [matrix]) (symmetric _)
    rw [total_read t ys ly, funext (out x), xorSum_xor, zero, total_read s xs lx]
    simp
  obtain ⟨f, hf⟩ := ISW.allocation n (count n) (pairs_length n).symm
  have label (w : WireId) : ∃ i : Fin n, w ∈ P → ∀ (p : Fin n) (δ : Words n k),
      i ≠ p → δ i = 0 → ∀ x y, BCZ.read s xs x i = BCZ.read s xs y i →
        masks (count n) base s y = ISW.shiftEquiv f (adjust p δ) (masks (count n) base s x) →
          valAt t x w = valAt t y w := by
    by_cases hw : w ∈ P
    · rcases region_cases ht (hP w hw) with ⟨lo, hi⟩ | ⟨u, rfl⟩
      · obtain ⟨i, h⟩ := gate w lo hi
        refine ⟨i, fun _ p δ hip hd x y he hm => h x y he ?_⟩
        rw [hm, shifted_row hf p δ _ i hip]
        simp [hd]
      · have hv : base + s.nextRand + u.val < N + s.size := by have := u.isLt; omega
        refine ⟨(f u).1, fun _ p δ hip hd x y _ hm => ?_⟩
        rw [ht.old _ _ hv, ht.old _ _ hv]
        change masks (count n) base s x u = masks (count n) base s y u
        rw [hm]
        change _ = masks (count n) base s x u ^^^ adjust p δ (f u).1 (f u).2
        simp [adjust, hip, hd]
    exact ⟨⟨0, by omega⟩, fun h => absurd h hw⟩
  choose index matchProbe using label
  let A := P.image index
  have hA : A.card ≤ P.card := Finset.card_image_le
  have hfree : (A ∪ O).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hfree
  refine ⟨A, hA, ⟨_, _, ht⟩, room, fun w hw => ?_, fun a b hab => ?_⟩
  · exact (Finset.mem_union.mp hw).elim (fun h => region_bound (hP w h) room)
      (fun h => hy w (pick_mem ly h))
  let δ := fun i : Fin n => BCZ.read s xs a i ^^^ BCZ.read s xs b i
  refine ⟨ISW.shiftEquiv f (adjust p δ), fun x y hxa hyb hm w hw => ?_⟩
  rcases Finset.mem_union.mp hw with h | h
  · have hi : index w ∈ A := Finset.mem_image_of_mem _ h
    have he : BCZ.read s xs a (index w) = BCZ.read s xs b (index w) := hab _ (mem_pick hi)
    exact matchProbe w h p δ (fun e => hp (e ▸ Finset.mem_union_left _ hi))
      (by simp [δ, he]) x y ((hx.read lx hxa _).trans (he.trans (hx.read lx hyb _).symm)) hm
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hip : i ≠ p := fun e => hp (e ▸ Finset.mem_union_right _ hi)
    change BCZ.read t ys x i = BCZ.read t ys y i
    rw [out, out, hm, shifted_row hf p δ _ i hip, xorSum_xor, ISW.xorSum_single,
      hx.read lx hxa, hx.read lx hyb]
    unfold δ
    calc
      _ = BCZ.read s xs a i ^^^ xorSum (matrix (masks (count n) base s x) i) ^^^
            (BCZ.read s xs b i ^^^ BCZ.read s xs b i) := by simp
      _ = _ := by ac_rfl

end Row

/-- The XOR refresh preserves the secret and consumes one word per pair.
Below the share count, only internal probes incur requests for input shares. -/
theorem rowRefresh_transfer (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, rowRefreshM base xs s = (ys, t) ∧ Step s t (n * (n - 1)) (n * (n - 1) / 2) 0 ∧
      Known base t ys ∧ ys.length = n ∧ (∀ x, total t ys x = total s xs x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t (n * (n - 1) / 2) (pick xs A) (P ∪ pick ys O) :=
  Row.simulate s xs hx lx hr

end Masking.PINIJoined
