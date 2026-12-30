/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.JointTransfer

/-!
# Strong simulation for early output requests at arbitrary orders

Take p charged probes and an output set O with p + O.card < n.
The joint budget covers requests in the left half and positions with
at least p + 1 later shares. With no charged probes, joint_simulation
covers every proper projection.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ Coron CGV Rec PINIModQ

variable {n a b k N base z r : ℕ} {s : Word.State k N} {xs : List WireId}

private theorem joint_merge {op : Core k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d) (hj : Joint d)
    (hn : a + b = n) (ha : a = n/2) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + words k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t g l, op.merge base z n c d xs s = (ds,t) ∧ Step s t g r l ∧ ds.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → Early P.card O →
        ∃ A : Finset WireId, A.card ≤ P.card ∧ (∀ j ∈ A, j ∈ xs) ∧
          Transfer base s t r A (P ∪ pick ds O) := by
  unfold words at cost
  have left : Known base s (xs.take a) := fun j h => hx j (List.mem_of_mem_take h)
  have right : Known base s (xs.drop a) := fun j h => hx j (List.mem_of_mem_drop h)
  have ld : (xs.drop a).length = b := by rw [List.length_drop]; omega
  obtain ⟨us, u, _, eu, hu, ku, lu, _, su⟩ := run_first hc (show a ≤ n by omega)
    hz vz left (by rw [List.length_take]; omega) (by omega)
  have room : base + u.nextRand + d.randCount ≤ N := by rw [hu.rand]; omega
  obtain ⟨vs, v, ev, hv⟩ := run_call d hd.wf hd.ports (right.keep hu) ld room
  have huv := hu.trans hv.step
  have zv (x) := (huv.old x _ hz).trans (vz x)
  obtain ⟨ds, t, _, et, ht, _, lt, _, st⟩ := sound (show a ≤ n by omega)
    (huv.valid hz) zv (ku.keep hv.step) (hv.known (right.keep hu) ld room)
    lu (by rw [hv.len, hn]) (by rw [huv.rand]; omega)
  refine ⟨ds,t,_,_,(bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast rfl (by omega) rfl,lt,fun P O hp h ho => ?_⟩
  obtain ⟨L,Q,cl,pl,pq,ml⟩ := split_region s u t P hp
  obtain ⟨R,T,cr,pr,pt,mr⟩ := split_region u v t Q pq
  obtain ⟨X,Y,cx,cy,tt⟩ := st T O pt (by omega)
  obtain ⟨U,V,cv,early,mb⟩ := joint_shift (z := z) hn ha hv.len O Y ho
  obtain ⟨C,cc,tb⟩ := joint_call hv hd hj (right.keep hu) ld room R U V pr
    (fun i hi => by have := early i hi; omega)
  have := Finset.card_union_le O X
  obtain ⟨A,ca,ma,ta⟩ := su L (O ∪ X) pl (by omega)
  have tt' : Transfer base v t _ (pick vs (U ∪ V) ∪ pick us (O ∪ X)) _ := tt.remove (by
    intro j he
    rcases Finset.mem_union.mp he with e | e
    · exact Or.inl (Finset.mem_union_right _ e)
    exact (mb j e).imp (Finset.mem_union_left _) (fun h => ⟨0,by rw [h]; exact zv⟩))
  have tv := KS.join_pick tb tt' mr ku lu (O ∪ X) Finset.Subset.rfl
  have tr := KS.join_pick ta tv ml right ld C (by rw [Finset.union_comm])
  refine ⟨A ∪ pick (xs.drop a) C,?_,?_,tr.cast (by omega)⟩
  · have : (pick (xs.drop a) C).card ≤ R.card + V.card := Finset.card_image_le.trans cc
    exact (Finset.card_union_le _ _).trans (by omega)
  intro j he
  exact (Finset.mem_union.mp he).elim (fun h => List.mem_of_mem_take (ma j h))
    (fun h => List.mem_of_mem_drop (pick_mem ld h))

private theorem joint_node {op : Core k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d) (hj : Joint d)
    (hn : a+b = n) (ha : a = n/2) (hr : r = c.randCount + d.randCount + words k n) :
    Joint (MaskedCircuit.build 1 n n 1 r (op.node n c d)) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u,eu,hu,vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds,t,_,_,et,ht,lt,sim⟩ := joint_merge sound hc hd hj hn ha hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) hr (by rw [ur]; exact le_rfl)
  have e : (op.node (N := 1 * n + r) n c d).run' = ([ds],t) := (bind_run eu).trans (bind_run et)
  intro P O h ho
  obtain ⟨raw,Q,hc',hQ,obs⟩ := secure_top _ u t ds e lt hu.size ur vu ht P
  replace hc' : raw.card + Q.card ≤ P.card := hc'
  obtain ⟨D,cD,hD,sim'⟩ := sim Q O hQ (by omega) (fun i hi => by have := ho i hi; omega)
  refine ⟨CGV.sharesIn n 0 (raw ∪ D), (card_sharesIn n 0 _).trans
    ((Finset.card_union_le _ _).trans (by omega)), fun x y hxy => ?_⟩
  have share (j : Fin n) (hj : shareId n 0 j ∈ raw ∪ D) : x 0 j = y 0 j :=
    hxy 0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have eq : ((Finset.univ : Finset (Fin 1)) ×ˢ O).image Prod.snd = O := by ext; simp
  refine obs (Finset.univ ×ˢ O) D (by rw [eq]; exact sim') x y (fun i j he => ?_) fun j he => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact share j (Finset.mem_union_left _ he)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (hD j he)
  have es := share ⟨l,List.mem_range.mp hl⟩ (Finset.mem_union_right _ he)
  exact (Word.valAt_share u x _ 0 ⟨l,List.mem_range.mp hl⟩).trans
    (es.trans (Word.valAt_share u y _ 0 ⟨l,List.mem_range.mp hl⟩).symm)

/-- The right-child induction needs no security of the left child beyond PINI. -/
theorem Core.joint {op : Core k} (sound : op.Sound) (n : ℕ) : Joint (op.circuit n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Core.circuit, Core.body, dite_eq_left hn]
      exact joint_node sound (Core.spec sound (n/2)).2.2 (Core.spec sound (n-n/2)).2.2
        (ih _ (by omega)) (by omega) rfl (treeSum_split _ hn)
    intro P O h _
    have eo : O = ∅ := Finset.card_eq_zero.mp (by omega)
    subst O
    obtain ⟨A,ha,hs⟩ := (Core.spec sound n).2.2.secure P ∅ (by simp; omega)
    exact ⟨A,ha,by simpa only [Finset.empty_union] using hs⟩

/-- A version in the notation of SNI. The output restriction vanishes for pure outputs. -/
theorem Core.joint_simulation {op : Core k} (sound : op.Sound) (n : ℕ) :
    let G := (op.circuit n).toGadget (wordInterp k)
    ∀ P O, P.card + O.card ≤ n-1 → (P.Nonempty → Early P.card (O.image Prod.snd)) →
      ∃ S, (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P ∪ G.outWires O)) S := by
  intro G P O h ho
  by_cases hp : P.Nonempty
  · have pos := Finset.card_pos.mpr hp
    have co : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
    obtain ⟨A,ca,sim⟩ := Core.joint sound n P _ (by omega) (ho hp)
    refine ⟨fun _ => A,fun _ => ca,sim.restrict_obs
      (Finset.union_subset_union Finset.Subset.rfl ?_)⟩
    apply Finset.image_mono
    intro p he
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ he⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp hp, Finset.empty_union]
  exact ⟨fun _ => ∅,by simp,Core.outputs sound n O (by omega)⟩

end Masking.PINIConv.Direct

namespace Masking.PINIConv

/-- Dense tree SNI budget with joint probes on the early outputs. -/
theorem piniRecA2B_joint (n k : ℕ) : Direct.Joint (piniRecA2B n k) :=
  Direct.Core.joint (Direct.dense_sound k) n

/-- Sparse tree SNI budget with joint probes on the early outputs. -/
theorem sparseRecA2B_joint (n k : ℕ) : Direct.Joint (sparseRecA2B n k) :=
  Direct.Core.joint (Direct.sparse_sound k) n

end Masking.PINIConv
