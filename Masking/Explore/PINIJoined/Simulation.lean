/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Adder

/-!
# Share indices in the simulators for addition

The simulator for `secAdd` can use the requested output indices on each
operand and at most one additional index per internal probe on each side.
An SNI refresh of one operand will absorb the extra indices on that side.
For the ripple circuit at width at most one, both index sets coincide.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits Word BCZ Coron CGV

variable {k N base n r : ℕ}

/-- Each operand has its own extra set of at most one index per internal probe.
The output requests give the same initial indices on both sides. -/
def SeparateIndices {V R W : Type*} [Fintype R] [DecidableEq W] [DecidableEq V]
    (G : Gadget (Fin 2) (Fin 1) n n V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
      Simulatable (G.obs (P ∪ G.outWiresAt A)) (fun i => A ∪ if i = 0 then X else Y)

private theorem lift_indices (hn : 0 < n)
    (body : BuildM (wordSignature k) (2 * n + r) (List (List WireId)))
    (u t : Word.State k (2 * n + r)) (ds : List WireId) (he : body.run' = ([ds], t))
    (hl : ds.length = n) (us : u.size = 1) (ur : u.nextRand = 0)
    (vu : ∀ x, valAt u x (2 * n + r) = 0) {g d : ℕ} (ht : Step u t g r d)
    (P : Finset (Option (Wire (MaskedCircuit.build 2 n n 1 r body).inputCount
      (MaskedCircuit.build 2 n n 1 r body).size))) (A : Finset (Fin n)) :
    ∃ (D : Finset (Fin n)) (Q : Finset WireId), D.card + Q.card ≤ P.card ∧
      (∀ j ∈ Q, Region (randId 2 n 0) u t j) ∧
      ∀ X Y : Finset (Fin n), Transfer (randId 2 n 0) u t r
        (pick (shareIds n 0) (A ∪ X) ∪ pick (shareIds n 1) (A ∪ Y)) (Q ∪ pick ds A) →
        let G := (MaskedCircuit.build 2 n n 1 r body).toGadget (wordInterp k)
        Simulatable (G.obs (P ∪ G.outWiresAt A))
          (fun i => A ∪ (D ∪ if i = 0 then X else Y)) := by
  obtain ⟨raw,Q,hc,hQ,top⟩ := secure_top body u t ds he hl us ur vu ht P
  let idx (i : WireId) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩
  refine ⟨raw.image idx, Q, (Nat.add_le_add_right Finset.card_image_le _).trans hc, hQ, ?_⟩
  intro X Y h G x y hxy
  have e : ((Finset.univ : Finset (Fin 1)) ×ˢ A).image Prod.snd = A := by
    ext j
    simp
  refine top (Finset.univ ×ˢ A) _ (by rw [e]; exact h) x y (fun i j hj => ?_) (fun l hl' => ?_)
  · have hj' : idx (shareId n i j) = j := by
      apply Fin.ext
      simp [idx, shareId, Nat.mod_eq_of_lt j.isLt]
    exact hxy i j (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, hj, hj'⟩)))
  · rcases Finset.mem_union.mp hl' with hx | hy
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (read_shares u x _ 0 i).trans ((hxy 0 i (by
        simp only [↓reduceIte, Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares u y _ 0 i).symm)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact (read_shares u x _ 1 i).trans ((hxy 1 i (by
        simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Finset.mem_union] at hi ⊢
        tauto)).trans (read_shares u y _ 1 i).symm)

private theorem ripple_short (s : Word.State k N) (xs ys : List WireId)
    {z : WireId} (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand ≤ N) (hk : k ≤ 1) :
    ∃ zs t, secAddRippleM base z xs ys s = (zs,t) ∧ Step s t (n + n) 0 0 ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (A : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ X : Finset (Fin n), X.card ≤ P.card ∧ Transfer base s t 0
          (pick xs (A ∪ X) ∪ pick ys (A ∪ X)) (P ∪ pick zs A) := by
  obtain ⟨as, u, eu, hu, ka, la, su⟩ := sim_xorShares s xs ys hx hy lx ly hr
  let os := List.replicate xs.length z
  have zero : ∀ j ∈ os, j < N + u.size ∧ ∀ x, valAt u x j = 0 := by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hu.valid hz, fun x => (hu.old _ _ hz).trans (vz x)⟩
  have lo : os.length = n := by simp [os, lx]
  obtain ⟨zs, t, et, ht, _, lz, st⟩ :=
    sim_xorShares u as os ka (known_const zero) la lo (by rw [hu.rand]; exact hr)
  refine ⟨zs,t,?_,hu.trans ht,lz,fun P A hp => ?_⟩
  · simp only [secAddRippleM, Nat.sub_eq_zero_of_le hk, rippleM, BuildM.bind_apply,
      BuildM.pure_apply, eu]
    exact et
  obtain ⟨L,R,c,hL,hR,hm⟩ := split_region s u t P hp
  obtain ⟨B,hB,b⟩ := st R A hR
  obtain ⟨C,hC,a⟩ := su L (A ∪ B) hL
  have b' : Transfer base u t 0 (pick as (A ∪ B)) _ := b.remove (by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, (zero j (pick_mem lo h)).2⟩)
  refine ⟨B ∪ C, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [← Finset.union_assoc]
  refine (a.seq b' Finset.subset_union_right).mono Finset.Subset.rfl ?_
  intro j hj
  have := hm j
  simp only [Finset.mem_union] at hj ⊢
  grind

/-- At widths zero and one the ripple program has a common simulation set
at every share count and order. -/
theorem secAddRipple_isPINI_of_le_one (n k t : ℕ) (hk : k ≤ 1) :
    IsPINI ((secAddRipple n k).toGadget (wordInterp k)) t := by
  apply IsPINI.each_order
  by_cases hn : n = 0
  · rw [hn]
    exact MixedPINI.isPINI_zero _
  let s := BuildState.empty (wordSignature k) (2 * n + rippleRand n k)
  obtain ⟨u, eu, hu, vu⟩ := Word.run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hr : randId 2 n 0 + u.nextRand ≤ 2 * n + rippleRand n k := by
    rw [ur]
    exact Nat.le_add_right _ _
  obtain ⟨ds,v,ev,hv,ld,sim⟩ := ripple_short (n := n) u _ _ hu.last vu
    (known_shares u 0 (by decide)) (known_shares u 1 (by decide))
    (by simp [shareIds]) (by simp [shareIds]) hr hk
  have he : (secAddRippleBody n k).run' = ([ds],v) := (bind_run eu).trans (bind_run ev)
  have eq : 0 = rippleRand n k := by simp [rippleRand, Nat.sub_eq_zero_of_le hk]
  intro P A _
  obtain ⟨D,Q,hc,hQ,top⟩ := lift_indices (Nat.pos_of_ne_zero hn) _ u v ds he ld
    hu.size ur vu (hv.cast rfl eq rfl) P A
  obtain ⟨X,hX,h⟩ := sim Q A hQ
  refine ⟨D ∪ X, (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hX _).trans hc), ?_⟩
  have sim' := top X X (h.cast eq)
  simp only [ite_self] at sim'
  exact sim'

/-! The individual transfer theorems used by `CGV.sim_secAdd` give a stronger
budget if we keep the requested output indices separate throughout. -/

private theorem add_indices (s : Word.State k N) (xs ys : List WireId)
    {z : WireId} (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + secAddRand n k ≤ N) :
    ∃ ds t, secAddM base z xs ys s = (ds,t) ∧
      Step s t (secAddGates n k) (secAddRand n k) (secAddAnds n k) ∧ ds.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          Transfer base s t (secAddRand n k)
            (pick xs (O ∪ X) ∪ pick ys (O ∪ Y)) (P ∪ pick ds O) := by
  unfold secAddRand at hr
  obtain ⟨ws,p,ep,hp,kw,lw,sp⟩ := sim_isw s xs ys hx hy lx ly (by omega)
  obtain ⟨as,q,eq,hq,ka,la,sq⟩ :=
    sim_xorShares p xs ys (hx.keep hp) (hy.keep hp) lx ly (by rw [hp.rand]; omega)
  have hpq := hp.trans hq
  have zero : ∀ j ∈ List.replicate xs.length z, j < N + q.size ∧ ∀ x, valAt q x j = 0 := by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hpq.valid hz, fun x => (hpq.old _ _ hz).trans (vz x)⟩
  have l₀ : (List.replicate xs.length z).length = n := by simpa using lx
  obtain ⟨us,v,ev,hv,ku,lu,sv⟩ := sim_carry (k - 1) q _ as ws (known_const zero)
    ka (kw.keep hq) l₀ la lw (by rw [hpq.rand]; omega)
  have hs := hpq.trans hv
  obtain ⟨ds,t,et,ht,_,ld,st⟩ :=
    sim_xorShares v as us (ka.keep hv) ku la lu (by rw [hs.rand]; omega)
  refine ⟨ds,t,secAdd_run ep eq ev et,(hs.trans ht).cast ?_ ?_ ?_,ld,fun P O hP hc => ?_⟩
  · unfold secAddGates
    omega
  · unfold secAddRand
    omega
  · unfold secAddAnds
    omega
  obtain ⟨P₁,R₁,c₁,h₁,hR₁,m₁⟩ := split_region s p t P hP
  obtain ⟨P₂,R₂,c₂,h₂,hR₂,m₂⟩ := split_region p q t R₁ hR₁
  obtain ⟨P₃,P₄,c₃,h₃,h₄,m₃⟩ := split_region q v t R₂ hR₂
  obtain ⟨B,cB,t₄⟩ := st P₄ O h₄
  have cOB := Finset.card_union_le O B
  obtain ⟨U,A,W,cA,cU,t₃⟩ := sv P₃ (O ∪ B) h₃ (by omega)
  have cW : W.card ≤ (U ∪ W).card := Finset.card_le_card Finset.subset_union_right
  obtain ⟨C,cC,t₂⟩ := sq P₂ (O ∪ B ∪ A) h₂
  obtain ⟨S,T,cS,cT,t₁⟩ := sp P₁ W h₁ (by omega)
  -- The initial carries are constants. Preserve the requested propagate shares.
  have tv : Transfer base q v _ (pick as A ∪ pick ws W) _ := t₃.remove (by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | h
    · rcases Finset.mem_union.mp hj with h | h
      · exact Or.inr ⟨0, (zero j (pick_mem l₀ h)).2⟩
      · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inl (Finset.mem_union_right _ h))
  have fv := tv.frame (pick as (O ∪ B)) ka (fun _ h => pick_mem la h)
  have fq := t₂.frame (pick ws W) kw (fun _ h => pick_mem lw h)
  have fp := t₁.frame (pick xs (O ∪ B ∪ A ∪ C) ∪ pick ys (O ∪ B ∪ A ∪ C)) (hx.append hy)
    fun _ h => (Finset.mem_union.mp h).elim
      (fun h => List.mem_append_left _ (pick_mem lx h))
      (fun h => List.mem_append_right _ (pick_mem ly h))
  have gv := fv.seq t₄ (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have gq := fq.seq gv (by
    intro j hj
    rw [pick_union as (O ∪ B) A]
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have gp := fp.seq gq (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  -- B, A and C are common. Only the first multiplication asks for S and T separately.
  have extra (I : Finset (Fin n)) (hi : I.card ≤ P₁.card) :
      (B ∪ A ∪ C ∪ I).card ≤ P.card := by
    have := Finset.card_union_le B A
    have := Finset.card_union_le (B ∪ A) C
    have := Finset.card_union_le (B ∪ A ∪ C) I
    omega
  refine ⟨B ∪ A ∪ C ∪ S,B ∪ A ∪ C ∪ T,extra S cS,extra T cT,(gp.mono ?_ ?_).cast ?_⟩
  · intro j hj
    simp only [← Finset.union_assoc]
    rw [pick_union xs _ S, pick_union ys _ T]
    simp only [Finset.mem_union] at hj ⊢
    grind
  · intro j hj
    simp only [Finset.mem_union] at hj ⊢
    rcases hj with hj | hj
    · rcases m₁ j hj with a | b
      · exact .inl (.inl (.inl a))
      rcases m₂ j b with a | b
      · exact .inr (.inl (.inl (.inl a)))
      rcases m₃ j b with a | b
      · exact .inr (.inr (.inl (.inl (.inl a))))
      · exact .inr (.inr (.inr (.inl b)))
    · exact .inr (.inr (.inr (.inr hj)))
  · unfold secAddRand
    omega

/-- The secure addition has separate sets of extra indices for the two
operands. The budget for each set excludes requests for outputs. -/
theorem secAdd_separateIndices (n k : ℕ) :
    SeparateIndices ((secAdd n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · intro P A hp
    obtain ⟨B,cB,hB⟩ := MixedPINI.isPINI_zero ((secAdd n k).toGadget (wordInterp k)) P A
      (by omega)
    refine ⟨B,B,cB,cB,?_⟩
    simp only [ite_self]
    exact hB
  let s := BuildState.empty (wordSignature k) (2 * n + secAddRand n k)
  obtain ⟨u,eu,hu,vu⟩ := Word.run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hr : randId 2 n 0 + u.nextRand + secAddRand n k ≤ 2 * n + secAddRand n k := by
    rw [ur]
    exact le_rfl
  obtain ⟨ds,v,ev,hv,ld,sim⟩ := add_indices (n := n) u _ _ hu.last vu
    (known_shares u 0 (by decide)) (known_shares u 1 (by decide))
    (by simp [shareIds]) (by simp [shareIds]) hr
  have he : (secAddBody n k).run' = ([ds],v) := (bind_run eu).trans (bind_run ev)
  intro P A hp
  obtain ⟨D,Q,hc,hQ,top⟩ := lift_indices (Nat.pos_of_ne_zero hn) _ u v ds he ld
    hu.size ur vu hv P A
  replace hc : D.card + Q.card ≤ P.card := hc
  obtain ⟨X,Y,hX,hY,h⟩ := sim Q A hQ (by omega)
  refine ⟨D ∪ X,D ∪ Y,(Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega),?_⟩
  have eq (i : Fin 2) : (if i = 0 then D ∪ X else D ∪ Y) = D ∪ if i = 0 then X else Y := by
    split <;> rfl
  simp only [eq]
  exact top X Y h

end Masking.PINIJoined
