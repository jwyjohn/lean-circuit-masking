/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CarryAdd
public import Masking.Explore.PINIJoined.Comparison

/-!
# Correctness and PINI with a direct first carry

The carry simulator requests a union of shares of the initial carry and
the first product. A share-wise shift preserves the indices of this union.
The product simulator can therefore supply both requests at the same time.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits PINIConv Word BCZ Coron CGV

variable {n k r : ℕ}

private abbrev start (n k r : ℕ) := BuildState.empty (wordSignature k) (2 * n + r)

private def Transfers (n k r : ℕ) (t : Word.State k (2 * n + r)) (ds : List WireId) : Prop :=
  ∀ (P : Finset WireId) (O : Finset (Fin n)),
    (∀ j ∈ P, Region (randId 2 n 0) (start n k r) t j) → P.card + O.card < n →
      ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
        Transfer (randId 2 n 0) (start n k r) t r
          (pick (shareIds n 0) (O ∪ X) ∪ pick (shareIds n 1) (O ∪ Y)) (P ∪ pick ds O)

private theorem core_run (n k : ℕ) :
    let r := carryRand n k
    let s := start n k r
    ∃ ds t, (carryBody n k).run' = ([ds], t) ∧
      Step s t (secAddGates n (k - 1) + n) r (secAddAnds n (k - 1)) ∧
      Valid t ds ∧ ds.length = n ∧
      (∀ x, total t ds x = total s (shareIds n 0) x + total s (shareIds n 1) x) ∧
      Transfers n k r t ds := by
  intro r s
  let xs := shareIds n 0
  let ys := shareIds n 1
  have hx := known_shares s 0 (by decide)
  have hy := known_shares s 1 (by decide)
  have lx : xs.length = n := by simp [xs, shareIds]
  have ly : ys.length = n := by simp [ys, shareIds]
  have hr : randId 2 n 0 + s.nextRand = 2 * n := rfl
  have er : r = n * (n - 1) / 2 + (k - 2) * (n * (n - 1) / 2) := by
    simp only [r, carryRand, secAddRand, Nat.sub_sub]
  obtain ⟨ws,p,ep,hp,kw,lw,vp,sp⟩ := part_isw s xs ys hx hy lx ly (by rw [hr]; omega)
  obtain ⟨as,q,eq,hq,ka,la,vq,sq⟩ := part_xor p xs ys (hx.keep hp) (hy.keep hp) lx ly
    (by rw [hp.rand, ← Nat.add_assoc, hr]; omega)
  have hpq := hp.trans hq
  obtain ⟨first,u,eu,hu,kf,lf,vu,su⟩ := part_unary (unary_shl 1) (isXorLinear_shiftLeft _)
    q ws (kw.keep hq) lw (by rw [hpq.rand, ← Nat.add_assoc, hr]; omega)
  have hpu := hpq.trans hu
  have room : randId 2 n 0 + u.nextRand + (k - 2) * (n * (n - 1) / 2) ≤ 2 * n + r := by
    rw [hpu.rand, ← Nat.add_assoc, hr, Nat.add_assoc]
    exact Nat.add_le_add_left er.ge _
  obtain ⟨us,v,ev,hv,ku,lu,sv⟩ := sim_carry (k - 2) u first as ws kf (ka.keep hu)
    (kw.keep (hq.trans hu)) lf la lw room
  obtain ⟨us',v',ev',_,_,_,vv⟩ := run_carry (k - 2) u first as ws kf.valid
    (ka.keep hu).valid (kw.keep (hq.trans hu)).valid lf la lw room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ev.symm.trans ev')
  have hpv := hpu.trans hv
  obtain ⟨ds,t,et,ht,kd,ld,vt,st⟩ := part_xor v as us (ka.keep (hu.trans hv)) ku la lu
    (by rw [hpv.rand, ← Nat.add_assoc, hr]; omega)
  refine ⟨ds,t,?_,(hpv.trans ht).cast ?_ ?_ ?_,kd.valid,ld,fun x => ?_,fun P O hP hc => ?_⟩
  · exact (bind_run ep).trans ((bind_run eq).trans ((bind_run eu).trans
      ((bind_run ev).trans (bind_run et))))
  · rw [secAddGates, show k - 1 - 1 = k - 2 by omega]
    omega
  · omega
  · rw [secAddAnds, show k - 1 - 1 = k - 2 by omega]
    omega
  · have ea : total u as x = total s xs x ^^^ total s ys x := by
      rw [total_keep hu ka.valid, vq, total_keep hp hx.valid, total_keep hp hy.valid]
    have ew : total u ws x = total s xs x &&& total s ys x := by
      rw [total_keep (hq.trans hu) kw.valid, vp]
    have ef : total u first x = goubinU (total s xs x) (total s ys x) 1 := by
      rw [vu, total_keep hq kw.valid, vp]
      simp [goubinU]
    rw [vt, total_keep hv (ka.keep hu).valid, ea, vv x _ _ 1 ea ew ef]
    exact (add_eq_xor_goubinU _ _ (1 + (k - 2)) (by omega)).symm
  obtain ⟨P₁,R₁,c₁,h₁,hR₁,m₁⟩ := split_region s p t P hP
  obtain ⟨P₂,R₂,c₂,h₂,hR₂,m₂⟩ := split_region p q t R₁ hR₁
  obtain ⟨P₃,R₃,c₃,h₃,hR₃,m₃⟩ := split_region q u t R₂ hR₂
  obtain ⟨P₄,P₅,c₄,h₄,h₅,m₄⟩ := split_region u v t R₃ hR₃
  obtain ⟨B,cB,t₅⟩ := st P₅ O h₅
  have := Finset.card_union_le O B
  obtain ⟨U,A,W,cA,cU,t₄⟩ := sv P₄ (O ∪ B) h₄ (by omega)
  obtain ⟨L,cL,t₃⟩ := su P₃ U h₃
  obtain ⟨C,cC,t₂⟩ := sq P₂ (O ∪ B ∪ A) h₂
  have := Finset.card_union_le (U ∪ W) L
  obtain ⟨S,T,cS,cT,t₁⟩ := sp P₁ (U ∪ W ∪ L) h₁ (by omega)
  have g₄ := t₄.next t₅ ((ka.keep hu).fix la (O ∪ B)) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto)
  have g₃ := t₃.next g₄ ((ka.fix la (O ∪ B ∪ A)).union ((kw.keep hq).fix lw W)) (by
    intro j hj
    rw [pick_union as (O ∪ B) A]
    simp only [Finset.mem_union] at hj ⊢
    tauto)
  have g₂ := t₂.next g₃ (kw.fix lw (U ∪ W ∪ L)) (by
    intro j hj
    simp only [pick_union, Finset.mem_union] at hj ⊢
    tauto)
  have g₁ := t₁.next g₂ ((hx.fix lx (O ∪ B ∪ A ∪ C)).union (hy.fix ly (O ∪ B ∪ A ∪ C))) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    tauto)
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₁.card) :
      (B ∪ A ∪ C ∪ I).card ≤ P.card := by
    have := Finset.card_union_le B A
    have := Finset.card_union_le (B ∪ A) C
    have := Finset.card_union_le (B ∪ A ∪ C) I
    omega
  refine ⟨B ∪ A ∪ C ∪ S,B ∪ A ∪ C ∪ T,extra S cS,extra T cT,(g₁.mono ?_ ?_).cast (by omega)⟩
  · intro j hj
    simp only [← Finset.union_assoc]
    rw [pick_union xs _ S, pick_union ys _ T]
    simp only [Finset.mem_union] at hj ⊢
    tauto
  · intro j hj
    simp only [Finset.mem_union] at hj ⊢
    rcases hj with h | h
    · rcases m₁ j h with h | h
      · exact .inl (.inl h)
      rcases m₂ j h with h | h
      · exact .inr (.inl (.inl h))
      rcases m₃ j h with h | h
      · exact .inr (.inr (.inl (.inl h)))
      rcases m₄ j h with h | h
      · exact .inr (.inr (.inr (.inl (.inl h))))
      exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

private theorem raw_value (hn : 0 < n) (s : Word.State k (2 * n + r))
    (x : Fin 2 → Words n k) (ρ : Words r k) (j : WireId) (hj : j < 2 * n) :
    valAt s (inputs x ρ) j =
      x ⟨j / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨j % n, Nat.mod_lt _ hn⟩ := by
  have h := valAt_share s x ρ ⟨j / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    ⟨j % n, Nat.mod_lt _ hn⟩
  simp only [shareId, Nat.div_add_mod] at h
  exact h

private theorem past_start (hn : 0 < n) (x : Fin 2 → Words n k) (ρ : Words r k) :
    Past (randId 2 n 0) (start n k r) (inputs x ρ) (inputs x fun _ => 0) := by
  intro j hj
  change j.val < 2 * n at hj
  have h := (raw_value hn (start n k r) x ρ j hj).trans
    (raw_value hn (start n k r) x (fun _ => 0) j hj).symm
  rw [valAt_input _ _ _ j.isLt, valAt_input _ _ _ j.isLt] at h
  exact h

private theorem masks_start (x : Fin 2 → Words n k) (ρ : Words r k) :
    masks r (randId 2 n 0) (start n k r) (inputs x ρ) = ρ :=
  funext fun i => valAt_rand (start n k r) x ρ i

private theorem Transfers.separate {t : Word.State k (2 * n + r)} {ds : List WireId}
    (sim : Transfers n k r t ds)
    (body : BuildM (wordSignature k) (2 * n + r) (List (List WireId)))
    (he : body.run' = ([ds], t)) (hl : ds.length = n)
    {g d : ℕ} (ht : Step (start n k r) t g r d) :
    SeparateIndices ((MaskedCircuit.build 2 n n 1 r body).toGadget (wordInterp k)) (n - 1) := by
  let c := MaskedCircuit.build 2 n n 1 r body
  let G := c.toGadget (wordInterp k)
  intro P O hp
  by_cases h : n = 0
  · obtain ⟨B,cB,hB⟩ := MixedPINI.isPINI_zero G P O (by omega)
    refine ⟨B,B,cB,cB,?_⟩
    simp only [ite_self]
    exact hB
  have hn := Nat.pos_of_ne_zero h
  let wid := fun w : Option (Wire c.inputCount c.size) => (w.map Wire.toId).getD 0
  let ids := P.image wid
  let raw := ids.filter (· < 2 * n)
  let Q := ids.filter (fun j => ¬ j < 2 * n)
  let idx := fun j : WireId => (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n)
  let D := raw.image idx
  have bound : raw.card + Q.card ≤ P.card :=
    (Finset.card_filter_add_card_filter_not (s := ids) (· < 2 * n)).trans_le Finset.card_image_le
  have region : ∀ j ∈ Q, Region (randId 2 n 0) (start n k r) t j := by
    intro j hj
    obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hj
    have hv : j < 2 * n + r + t.size := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
      cases w with
      | none => change 0 < _; omega
      | some w =>
        have hw : Wire.toId w < c.inputCount + c.size :=
          (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
        have hs : c.size = t.size := congrArg (fun res => res.2.size) he
        exact hw.trans_eq (congrArg (c.inputCount + ·) hs)
    unfold Region
    rw [ht.rand]
    simp only [start, BuildState.empty, randId, Nat.add_zero, Nat.zero_add]
    by_cases hlt : j < 2 * n + r
    · exact .inr ⟨Nat.le_of_not_gt hj,hlt⟩
    exact .inl ⟨Nat.le_of_not_gt hlt,hv⟩
  obtain ⟨X,Y,cX,cY,hs⟩ := sim Q O region (by omega)
  have cD : D.card ≤ raw.card := Finset.card_image_le
  refine ⟨D ∪ X,D ∪ Y,(Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega),?_⟩
  intro x y hxy
  obtain ⟨e,heq⟩ := hs.solve (inputs x fun _ => 0) (inputs y fun _ => 0) (by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (read_shares (start n k r) x _ 0 i).trans ((hxy 0 i (by
        simp only [↓reduceIte, Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares _ y _ 0 i).symm)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (read_shares (start n k r) x _ 1 i).trans ((hxy 1 i (by
        simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares _ y _ 1 i).symm))
  refine sameDist_of_equiv e fun ρ => ?_
  change Words r k at ρ
  have matchIds := heq (inputs x ρ) (inputs y (e ρ)) (past_start hn x ρ) (past_start hn y (e ρ))
    (by rw [masks_start, masks_start])
  funext w
  change G.wire w.val y (e ρ) = G.wire w.val x ρ
  rcases Finset.mem_union.mp w.property with hw | hw
  · have hm : wid w.val ∈ ids := Finset.mem_image_of_mem _ hw
    cases ew : w.val with
    | none => rfl
    | some v =>
      rw [ew] at hm
      have wire (z : Fin 2 → Words n k) (τ : Words r k) :
          G.wire (some v) z τ = valAt t (inputs z τ) (wid (some v)) := by
        have hh := wire_val (o := n) body z τ (Wire.toId
          (show Wire (2 * n + r) body.run'.2.size from v))
        rw [resolve_toId] at hh
        exact hh.trans (by change valAt body.run'.2 _ (wid (some v)) = _; rw [he])
      rw [wire, wire]
      symm
      by_cases hlt : wid (some v) < 2 * n
      · rw [raw_value hn t x ρ _ hlt, raw_value hn t y (e ρ) _ hlt]
        exact hxy _ _ (Finset.mem_union_right _ (by
          split <;> exact Finset.mem_union_left _ (Finset.mem_image_of_mem idx
            (show wid (some v) ∈ raw from Finset.mem_filter.mpr ⟨hm,hlt⟩))))
      exact matchIds _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hlt⟩))
  · obtain ⟨⟨i,j⟩,hj,eq⟩ := Finset.mem_image.mp hw
    rw [← eq]
    have hv := matchIds _ (Finset.mem_union_right _ (mem_pick (Finset.mem_product.mp hj).2))
    exact (output_read he hl y (e ρ) i j).trans (hv.symm.trans (output_read he hl x ρ i j).symm)

/-- Lift a transfer from the empty builder to separate input indices.
The body can begin with an arbitrary gate. -/
theorem separateIndices_of_transfer
    (body : BuildM (wordSignature k) (2 * n + r) (List (List WireId)))
    {t : Word.State k (2 * n + r)} {ds : List WireId}
    (he : body.run' = ([ds], t)) (hl : ds.length = n)
    {g d : ℕ} (ht : Step (BuildState.empty _ _) t g r d)
    (sim : ∀ (P : Finset WireId) (O : Finset (Fin n)),
      (∀ j ∈ P, Region (randId 2 n 0) (BuildState.empty _ _) t j) → P.card + O.card < n →
        ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer (randId 2 n 0) (BuildState.empty _ _) t r
            (pick (shareIds n 0) (O ∪ X) ∪ pick (shareIds n 1) (O ∪ Y)) (P ∪ pick ds O)) :
    SeparateIndices ((MaskedCircuit.build 2 n n 1 r body).toGadget (wordInterp k)) (n - 1) :=
  Transfers.separate sim body he hl ht

/-- The gate and output checks pass. The allocation counter matches the declared count. -/
theorem carryCore_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (carryRand n k) (carryBody n k) = true := by
  obtain ⟨ds,t,he,ht,hd,ld,_⟩ := core_run n k
  exact buildOk_single he ht.ok (by simpa [start, BuildState.empty] using ht.rand) hd ld

/-- The loop begins at carry one. After the remaining steps the XOR is the sum. -/
theorem carryCore_implements (n k : ℕ) :
    Implements ((carryCore n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  obtain ⟨ds,t,he,_,_,ld,vt,_⟩ := core_run n k
  intro x ρ i
  refine (congrArg (List.foldr (· ^^^ ·) 0) (output_list he ld x ρ i)).trans ((vt _).trans ?_)
  exact congrArg₂ (· + ·) (total_shares _ x ρ 0) (total_shares _ x ρ 1)

/-- Each operand of the addition core uses its own set of additional indices. -/
theorem carryCore_separateIndices (n k : ℕ) :
    SeparateIndices ((carryCore n k).toGadget (wordInterp k)) (n - 1) := by
  obtain ⟨ds,t,he,ht,_,ld,_,hs⟩ := core_run n k
  exact hs.separate _ he ld ht

/-- The core uses one shift layer more than the gate budget at width `k - 1`. -/
theorem carryCore_size (n k : ℕ) :
    (carryCore n k).size = secAddGates n (k - 1) + n := by
  obtain ⟨ds,t,he,ht,_⟩ := core_run n k
  change (carryBody n k).run'.2.size = _
  rw [he]
  simpa [start, BuildState.empty] using ht.size

private def Verified (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n) : Prop :=
  c.WellFormed ∧ c.Complete ∧
    Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) ∧ ∀ t, IsPINI (c.toGadget (wordInterp k)) t

private theorem verify (n k : ℕ) : Verified (carryAdd n k) := by
  unfold carryAdd
  split
  · exact ⟨piniAdd_wellFormed n k,piniAdd_complete n k,piniAdd_implements n k,piniAdd_isPINI n k⟩
  refine ⟨seqCircuit_wellFormed _ _ _ (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
    (carryCore_buildOk n k)), seqCircuit_complete _ _ _ (onFirst_complete
      (MaskedCircuit.complete_build 1 n n 1 _ (fullRefreshBody n k))), ?_,fun t => ?_⟩
  · exact seqCircuit_implements (wordInterp k) (carryCore_implements n k)
      (onFirst_implements _ (fullRefresh_implements n k))
  · exact (onFirst_seq_isPINI (fullRefresh n k) (fullRefresh_wellFormed n k)
      (readsRands_build 2 n n 1 _ (carryBody n k)) (fullRefresh_isSNI n k)
      (carryCore_separateIndices n k)).each_order t

/-- All output positions of the adder select program wires. -/
theorem carryAdd_wellFormed (n k : ℕ) : (carryAdd n k).WellFormed := (verify n k).1

/-- All declared input shares and random words have ports. -/
theorem carryAdd_complete (n k : ℕ) : (carryAdd n k).Complete := (verify n k).2.1

/-- The adder returns a Boolean sharing of the sum for every tape. -/
theorem carryAdd_implements (n k : ℕ) :
    Implements ((carryAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) :=
  (verify n k).2.2.1

/-- One refresh and the direct first carry give PINI at every order. -/
theorem carryAdd_isPINI (n k t : ℕ) :
    IsPINI ((carryAdd n k).toGadget (wordInterp k)) t :=
  (verify n k).2.2.2 t

/-- Probing security holds up to one fewer probes than shares. -/
theorem carryAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((carryAdd (n + 1) k).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (carryAdd_isPINI (n + 1) k n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

/-- The small cases use one gate per share. -/
theorem carryAdd_cost_small (n k : ℕ) (h : k ≤ 1 ∨ n ≤ 1) :
    (carryAdd n k).size = n ∧ (carryAdd n k).randCount = 0 := by
  rw [carryAdd, ite_eq_left h]
  exact piniAdd_cost_small n k h

/-- Direct initialization removes a multiplication, an XOR layer and the constant gate. -/
theorem carryAdd_cost (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (carryAdd n k).size = n ^ 2 + 3 * n ^ 2 * (k - 1) ∧
    (carryAdd n k).randCount = k * (n * (n - 1) / 2) := by
  rw [carryAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega)]
  change (fullRefresh n k).size + (carryCore n k).size = _ ∧
    n * (n - 1) / 2 + secAddRand n (k - 1) = _
  rw [fullRefresh_size, carryCore_size, secAddGates_eq n (k - 1) (by omega),
    secAddRand_eq n (k - 1) (by omega)]
  have h (x m : ℕ) (hm : 1 ≤ m) : x + (m - 1) * x = m * x := by
    rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  refine ⟨?_, h _ _ (by omega)⟩
  have hh := h n n (by omega)
  rw [Nat.mul_comm (n - 1) n, ← pow_two] at hh
  omega

/-- With at least two bits and shares this saves one word per share pair.
The equality accounts for the gate savings without natural subtraction. -/
theorem carryAdd_savings (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (piniAdd n k).size + n = (carryAdd n k).size + 3 * n ^ 2 + 1 ∧
    (piniAdd n k).randCount = (carryAdd n k).randCount + n * (n - 1) / 2 := by
  rw [(piniAdd_cost n k hn hk).1, (piniAdd_cost n k hn hk).2, (carryAdd_cost n k hn hk).1,
    (carryAdd_cost n k hn hk).2, Nat.succ_mul k]
  have hn' : n * (n - 1) + n = n ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), pow_two]
  have hk' : 3 * n ^ 2 * (k - 1) + 3 * n ^ 2 = 3 * n ^ 2 * k := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- The direct first carry costs fewer gates and words when both parameters
are at least two. -/
theorem carryAdd_lt_piniAdd (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (carryAdd n k).size < (piniAdd n k).size ∧
    (carryAdd n k).randCount < (piniAdd n k).randCount := by
  obtain ⟨hg,hr⟩ := carryAdd_savings n k hn hk
  have h : 2 ≤ n * (n - 1) := (show 2 ≤ 2 * 1 by decide).trans (Nat.mul_le_mul hn (by omega))
  have hl : n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The direct first carry saves gates against the conversion network at
every width and share count. It saves random words exactly when `2 ≤ n`. -/
theorem carryAdd_vs_conversion (n k g r : ℕ)
    (hg : g = 2 * (coronGates n + 1) + n + (cgvA2BGates n k + 1))
    (hr : r = 2 * coronRand n + cgvA2BRand n k) :
    (carryAdd n k).size < g ∧ (carryAdd n k).randCount ≤ r ∧
      ((carryAdd n k).randCount < r ↔ 2 ≤ n) := by
  have h := piniAdd_vs_conversion n k g r hg hr
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · rw [carryAdd, ite_eq_left hs]
    exact h
  have := carryAdd_lt_piniAdd n k (by omega) (by omega)
  omega

end Masking.PINIJoined
