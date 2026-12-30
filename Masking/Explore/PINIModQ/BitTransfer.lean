/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.BitProgram

/-!
# Simulation for one or two public thresholds

Pass the same requested indices to both prefix sums. Their extra
requests together cost at most the number of probes in the sums.
The final refresh absorbs requests for output shares.
-/

@[expose] public section

namespace Masking.PINIModQ
open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIConv.KS PINIJoined

variable {n k N r g d base : ℕ}

private def LocalSum (n base g r d : ℕ)
    (f : ℕ → ℕ → List WireId → BuildM (wordSignature k) N (List WireId))
    (F : BitVec k → BitVec k) : Prop :=
  ∀ {z : ℕ} (s : Word.State k N) (xs : List WireId),
    z < N + s.size → (∀ x, valAt s x z = 0) →
    Known base s xs → xs.length = n → base + s.nextRand + r ≤ N →
    ∃ ys t, f base z xs s = (ys,t) ∧ Step s t g r d ∧
      Known base t ys ∧ ys.length = n ∧
      (∀ x, 0 < n → total t ys x = F (total s xs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset (Fin n), A.card ≤ P.card ∧
          Transfer base s t r (pick xs (O ∪ A)) (P ∪ pick ys O)

private theorem biased (c : ℕ) :
    LocalSum n base (1+prefixGates n k) (prefixRand n k) (prefixAnds n k)
      (biasedM (N := N) c) (· + bias k c) :=
  fun s xs => prefix_const_transfer (bias k c) s xs

private theorem window (q : ℕ) :
    LocalSum n base (2*(1+prefixGates n k)+n) (2*prefixRand n k) (2*prefixAnds n k)
      (windowM (N := N) q) (fun x => (x + bias k (lo q)) ^^^ (x + bias k (hi q))) := by
  intro z s xs hz vz hs ls hr
  obtain ⟨a,u,eu,hu,ku,lu,vu,su⟩ := biased (lo q) s xs hz vz hs ls (by omega)
  obtain ⟨b,v,ev,hv,kv,lv,vv,sv⟩ :=
    biased (hi q) u xs (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
      (hs.keep hu) ls (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨ys,t,et,ht,kt,lt,vt,st⟩ :=
    part_xor v a b (ku.keep hv) kv lu lv (by rw [huv.rand]; omega)
  refine ⟨ys,t,(bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast (by omega) (by omega) (by omega), kt,lt,fun x hn => ?_,
    fun P O hP hc => ?_⟩
  · rw [vt, total_keep hv ku.valid, vu x hn, vv x hn, total_keep hu hs.valid]
  obtain ⟨L,Q,c₁,hL,hQ,m₁⟩ := split_region s u t P hP
  obtain ⟨M,R,c₂,hM,hR,m₂⟩ := split_region u v t Q hQ
  obtain ⟨D,cD,tr⟩ := st R O hR
  have := Finset.card_union_le O D
  obtain ⟨Y,cY,tm⟩ := sv M (O ∪ D) hM (by omega)
  obtain ⟨X,cX,tl⟩ := su L (O ∪ D) hL (by omega)
  have mid := join_pick tm tr m₂ ku lu (O ∪ D) (by rw [Finset.union_comm])
  have all := join_pick tl mid m₁ hs ls (O ∪ D ∪ Y) (by rw [Finset.union_comm])
  have := Finset.card_union_le D X
  refine ⟨D ∪ X ∪ Y,(Finset.card_union_le _ _).trans (by omega),
    (all.mono ?_ Finset.Subset.rfl).cast (by omega)⟩
  simp only [pick_union]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  tauto

private theorem bit_cert
    {f : ℕ → ℕ → List WireId →
      BuildM (wordSignature k) (1*n+bitRand n r) (List WireId)}
    {F : BitVec k → BitVec k} (hf : LocalSum n (randId 1 n 0) g r d f F) :
    Certified (bitBody n k r f) (g+n*(n-1)+n)
      (fun x y => 0 < n → y = high (F (xorSum x))) := by
  let s := BuildState.empty (wordSignature k) (1*n+bitRand n r)
  obtain ⟨u,eu,hu,vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have ls : (shareIds n 0).length = n := by simp [shareIds]
  have room : randId 1 n 0 + u.nextRand + r + n*(n-1)/2 ≤ 1*n+bitRand n r := by
    rw [ur, bitRand, Nat.add_zero, Nat.add_assoc]
    exact le_rfl
  obtain ⟨a,v,ev,hv,kv,lv,vv,sv⟩ :=
    hf u _ hu.last vu (known_shares u 0 (by decide)) ls ((Nat.le_add_right _ _).trans room)
  obtain ⟨b,w,ew,hw,kw,lw,vw,sw⟩ :=
    rowRefresh_transfer v a kv lv (by rw [hv.rand, ← Nat.add_assoc]; exact room)
  obtain ⟨ys,t,et,ht,kt,lt,vt,st⟩ :=
    part_unary (unary_shr (k-1)) (isXorLinear_ushiftRight _) w b kw lw
      (by rw [(hv.trans hw).rand, ← Nat.add_assoc, ← Nat.add_assoc]; exact room)
  refine ⟨u,t,ys,_,hu,vu,(bind_run eu).trans ((bind_run ev).trans
    ((bind_run ew).trans (bind_run et))), ((hv.trans hw).trans ht).cast rfl rfl rfl,
    kt.valid,lt,fun x ρ hn => ?_,fun P O hP hc => ?_⟩
  · rw [vt, vw, vv _ hn]
    exact congrArg (fun a => high (F a)) (total_shares u x ρ 0)
  obtain ⟨L,Q,c₁,hL,hQ,m₁⟩ := split_region u v t P hP
  obtain ⟨M,R,c₂,hM,hR,m₂⟩ := split_region v w t Q hQ
  obtain ⟨D,cD,tr⟩ := st R O hR
  have := Finset.card_union_le O D
  obtain ⟨Y,cY,tm⟩ := sw M (O ∪ D) hM (by omega)
  obtain ⟨X,cX,tl⟩ := sv L Y hL (by omega)
  refine ⟨_,Finset.card_image_le.trans ((Finset.card_union_le Y X).trans (by omega)),
    fun _ hj => pick_mem ls hj, ?_⟩
  exact KS.join tl (KS.join tm tr m₂ Finset.Subset.rfl) m₁ Finset.Subset.rfl

/-- A comparison needs one biased addition and a single refresh. -/
theorem geConst_cert (n k c : ℕ) :
    Certified (bitBody n k (prefixRand n k) (biasedM c))
      (1+prefixGates n k+n*(n-1)+n)
      (fun x y => 0 < n → y = high (xorSum x + bias k c)) :=
  bit_cert (n := n) (k := k) (r := prefixRand n k) (f := biasedM c)
    (F := (· + bias k c)) (d := prefixAnds n k) (biased c)

/-- The two biased additions share the initial zero and the last refresh. -/
theorem intervalQ_cert (n k q : ℕ) :
    Certified (bitBody n k (2*prefixRand n k) (windowM q))
      (2*(1+prefixGates n k)+n+n*(n-1)+n)
      (fun x y => 0 < n → y = intervalWord q (xorSum x)) :=
  bit_cert (n := n) (k := k) (r := 2*prefixRand n k) (f := windowM q)
    (F := fun x => (x + bias k (lo q)) ^^^ (x + bias k (hi q)))
    (d := 2*prefixAnds n k) (window q)

end Masking.PINIModQ
