/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Composition

/-!
# From the wires of a program to the gadget of a circuit

The programs of this directory start with one constant gate with the value zero. Then they do one
part from the state `u` to the state `t`. The theorem `Masking.CGV.secure_top` changes a simulator
for this part into a statement about the observations of the gadget.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k m n r : ℕ}

/-- The input shares are known at the start. -/
theorem known_shares (u : Word.State k (m * n + r)) (i : ℕ) (hi : i < m) :
    Known (randId m n 0) u (shareIds n i) := by
  intro j hj
  have hv := valid_shares (BuildState.empty (wordSignature k) (m * n + r)) i hi j hj
  refine ⟨valid_shares u i hi j hj, fun x y hxy => ?_⟩
  have hlt : j < m * n := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
    have e := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul, Nat.mul_comm i] at e
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hl) (n * i)) e
  have hv' : j < m * n + r := Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  rw [valAt_input u x j hv', valAt_input u y j hv']
  exact hxy ⟨j, hv'⟩ (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))

/-- The input shares have the values of the input vector. -/
theorem read_shares (u : Word.State k (m * n + r)) (x : Fin m → Words n k) (ρ : Words r k)
    (i : Fin m) (j : Fin n) : BCZ.read u (shareIds n i) (inputs x ρ) j = x i j := by
  have hj : j.val < (shareIds n i).length := by simp [shareIds]
  rw [read_get _ _ _ _ hj]
  simp only [shareIds, List.getElem_map, List.getElem_range]
  exact valAt_share u x ρ i j

/-- The secret of an input sharing. -/
theorem total_shares (u : Word.State k (m * n + r)) (x : Fin m → Words n k) (ρ : Words r k)
    (i : Fin m) : total u (shareIds n i) (inputs x ρ) = xorSum (x i) :=
  congrArg (List.foldr (· ^^^ ·) 0) (map_shares u x ρ i)

private theorem top_masks (u : Word.State k (m * n + r)) (hu : u.nextRand = 0)
    (x : Fin m → Words n k) (ρ : Words r k) : masks r (randId m n 0) u (inputs x ρ) = ρ := by
  funext i
  unfold masks
  rw [hu]
  exact valAt_rand u x ρ i

private theorem share_of_lt {j : ℕ} (hj : j < m * n) :
    ∃ (i : Fin m) (l : Fin n), shareId n i l = j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  refine ⟨⟨j / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨j % n, Nat.mod_lt _ hn⟩, ?_⟩
  exact Nat.div_add_mod j n

private theorem past_inputs (u : Word.State k (m * n + r)) (hu : u.nextRand = 0)
    (x : Fin m → Words n k) (ρ : Words r k) :
    Past (randId m n 0) u (inputs x ρ) (inputs x fun _ => 0) := by
  intro i hi
  rw [hu] at hi
  obtain ⟨a, l, h⟩ := share_of_lt (m := m) (n := n) (j := i.val) hi
  have e (ρ : Words r k) : inputs x ρ i = x a l := by
    have hv := valAt_share u x ρ a l
    rw [valAt_input u _ _ (h.symm ▸ i.isLt)] at hv
    rw [← hv]
    exact congrArg (inputs x ρ) (Fin.ext h.symm)
  rw [e, e]

/-- Change a simulator for the wires into a statement about the gadget. The set `raw` has the
probes on the input shares. The set `Q` has the probes in the part. -/
theorem secure_top (body : BuildM (wordSignature k) (m * n + r) (List (List WireId)))
    (u t : Word.State k (m * n + r)) (ds : List WireId) (he : body.run' = ([ds], t))
    (hl : ds.length = n) (us : u.size = 1) (ur : u.nextRand = 0)
    (vu : ∀ x, valAt u x (m * n + r) = 0) {g d : ℕ} (ht : Step u t g r d)
    (P : Finset (Option (Wire (MaskedCircuit.build m n n 1 r body).inputCount
      (MaskedCircuit.build m n n 1 r body).size))) :
    ∃ raw Q : Finset WireId, raw.card + Q.card ≤ P.card ∧
      (∀ j ∈ Q, Region (randId m n 0) u t j) ∧
      ∀ (O : Finset (Fin 1 × Fin n)) (A : Finset WireId),
        Transfer (randId m n 0) u t r A (Q ∪ pick ds (O.image Prod.snd)) →
        ∀ x y : Fin m → Words n k,
          (∀ (i : Fin m) (j : Fin n), shareId n i j ∈ raw → x i j = y i j) →
          (∀ j ∈ A, valAt u (inputs x fun _ => 0) j = valAt u (inputs y fun _ => 0) j) →
          let G := (MaskedCircuit.build m n n 1 r body).toGadget (wordInterp k)
          SameDist (G.obs (P ∪ G.outWires O) x) (G.obs (P ∪ G.outWires O) y) := by
  let c := MaskedCircuit.build m n n 1 r body
  let G := c.toGadget (wordInterp k)
  let wid : Option (Wire c.inputCount c.size) → WireId := fun w => (w.map Wire.toId).getD 0
  let out : Fin 1 × Fin n → WireId := fun p => ds.getD p.2.val 0
  have wire (x : Fin m → Words n k) (ρ : Words r k) (w : Wire c.inputCount c.size) :
      G.wire (some w) x ρ = valAt t (inputs x ρ) (wid (some w)) := by
    have h := wire_val (o := n) body x ρ (Wire.toId
      (show Wire (m * n + r) body.run'.2.size from w))
    rw [resolve_toId] at h
    exact h.trans (by change valAt body.run'.2 _ (wid (some w)) = _; rw [he])
  have output (x : Fin m → Words n k) (ρ : Words r k) (p : Fin 1 × Fin n) :
      G.wire (G.out p.1 p.2) x ρ = valAt t (inputs x ρ) (out p) := by
    have hi : p.2.val < ds.length := hl.symm ▸ p.2.isLt
    have h := congrArg (fun l => l[p.2.val]?) (output_list he hl x ρ p.1)
    simp only [List.getElem?_ofFn, p.2.isLt, ↓reduceDIte, Fin.eta,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
    refine (Option.some.inj h).trans ?_
    change _ = BCZ.read t ds (inputs x ρ) p.2
    rw [read_get _ _ _ _ hi]
  let ids := P.image wid
  let raw := ids.filter (· < m * n)
  let Q := (ids.filter (fun i => ¬ i < m * n)).erase (m * n + r)
  have bound : ∀ i ∈ ids, i < m * n + r + t.size := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
    cases w with
    | none =>
      have := ht.size
      change 0 < m * n + r + t.size
      omega
    | some w =>
      have hw : Wire.toId w < c.inputCount + c.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      have hs : c.size = t.size := congrArg (fun res => res.2.size) he
      exact hw.trans_eq (congrArg (c.inputCount + ·) hs)
  refine ⟨raw, Q, ?_, ?_, fun O A sim x y hraw hA => ?_⟩
  · exact ((Nat.add_le_add_left Finset.card_erase_le raw.card).trans_eq
      (Finset.card_filter_add_card_filter_not (s := ids) (· < m * n))).trans Finset.card_image_le
  · intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hm, hj'⟩ := Finset.mem_filter.mp hmem
    have hj'' := bound j hm
    unfold Region
    rw [us, ht.rand, ur]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · right
      simp only [randId, Nat.add_zero, Nat.zero_add]
      exact ⟨Nat.le_of_not_gt hj', h⟩
    · exact Or.inl ⟨h, hj''⟩
  obtain ⟨p, hp⟩ := sim.solve _ _ hA
  have key (ρ : Words r k) : ∀ j ∈ ids ∪ pick ds (O.image Prod.snd),
      valAt t (inputs x ρ) j = valAt t (inputs y (p ρ)) j := by
    have h := hp (inputs x ρ) (inputs y (p ρ)) (past_inputs u ur x ρ) (past_inputs u ur y (p ρ))
      (by rw [top_masks u ur, top_masks u ur])
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · by_cases hlt : j < m * n
      · obtain ⟨i, l, rfl⟩ := share_of_lt hlt
        rw [valAt_share, valAt_share]
        exact hraw i l (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      by_cases hz : j = m * n + r
      · subst j
        have hv : m * n + r < m * n + r + u.size := by omega
        rw [ht.old _ _ hv, ht.old _ _ hv, vu, vu]
      · exact h j (Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hz, Finset.mem_filter.mpr ⟨hj, hlt⟩⟩))
    · exact h j (Finset.mem_union_right _ hj)
  refine sameDist_of_equiv p fun ρ => ?_
  funext w
  change G.wire w.val y (p ρ) = G.wire w.val x ρ
  rcases Finset.mem_union.mp w.property with hw | hw
  · have h := key ρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem wid hw))
    cases e : w.val with
    | none => rfl
    | some v =>
      rw [e] at h
      exact (wire y _ v).trans (h.symm.trans (wire x _ v).symm)
  · obtain ⟨q, hq, hw⟩ := Finset.mem_image.mp hw
    have h := key ρ _ (Finset.mem_union_right _ (mem_pick (Finset.mem_image_of_mem Prod.snd hq)))
    rw [← hw]
    exact (output y _ q).trans (h.symm.trans (output x _ q).symm)

/-- The input shares with a wire in a set. -/
def sharesIn (n i : ℕ) (A : Finset WireId) : Finset (Fin n) :=
  Finset.univ.filter fun j => shareId n i j ∈ A

/-- Different shares have different wires. -/
theorem card_sharesIn (n i : ℕ) (A : Finset WireId) : (sharesIn n i A).card ≤ A.card := by
  refine Finset.card_le_card_of_injOn (fun j : Fin n => shareId n i j)
    (fun j hj => (Finset.mem_filter.mp hj).2) ?_
  intro a _ b _ h
  exact Fin.ext (Nat.add_left_cancel h)

end Masking.CGV
