/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.StrongCore
public import Masking.Explore.PINIConv.Joint

/-!
# Exact full-order SNI criterion for the direct trees

The independent tape of the right child can realize any sharing of
zero while leaving the refreshed left operand unchanged.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ Coron CGV Rec

variable {n k a b r m : ℕ}

private def offset (hn : a + b = n) : Fin b ↪ Fin n where
  toFun i := ⟨a+i.val,by omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem put (u : Word.State k (1*n+r)) (room : u.nextRand + m ≤ r)
    (ρ : Words r k) (τ : Words m k) :
    ∃ σ : Words r k, Past (randId 1 n 0) u (inputs 0 σ) (inputs 0 ρ) ∧
      masks m (randId 1 n 0) u (inputs 0 σ) = τ := by
  let σ (i : Fin r) := if h : u.nextRand ≤ i.val ∧ i.val < u.nextRand + m then
    τ ⟨i.val-u.nextRand,by omega⟩ else ρ i
  refine ⟨σ,fun i hi => ?_,?_⟩
  · obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective i
    cases p with
    | inl p => simp [inputs,stdSrc]
    | inr p =>
      have hp : 1*n+p.val < randId 1 n 0 + u.nextRand := hi
      unfold randId at hp
      simp [inputs,stdSrc,σ,show ¬ u.nextRand ≤ p.val by omega]
  funext i
  let j : Fin r := ⟨u.nextRand+i.val,by omega⟩
  have e : randId 1 n 0 + u.nextRand + i.val = randId 1 n j := by
    simp [randId,j,Nat.add_assoc]
  rw [masks,e,valAt_rand]
  simp [σ,j,i.isLt]

private theorem node_limit {op : Core k} (kind : op = dense k ∨ op = sparse k)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d)
    (ud : HasUniformOutput (d.toGadget (wordInterp k)) 0 0 (xorEncoding b k) 0)
    (hn : a + b = n) (ha : 1 ≤ a) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (cost : r = c.randCount + d.randCount + words k n)
    (unif : HasUniformOutput
      ((MaskedCircuit.build 1 n n 1 r (op.node n c d)).toGadget (wordInterp k)) 0 0
        (xorEncoding n k) 0) :
    ¬ IsSNI ((MaskedCircuit.build 1 n n 1 r (op.node n c d)).toGadget (wordInterp k)) b := by
  let N := 1*n+r
  let base := randId 1 n 0
  let s := BuildState.empty (wordSignature k) N
  let z := N
  let xs := shareIds n 0
  let f := offset hn
  have hf (i : Fin b) : (f i).val = a + i.val := rfl
  have hN : base+r = N := rfl
  have lx : xs.length = n := by simp [xs,shareIds]
  unfold words at cost
  obtain ⟨q,eq,hq,vq⟩ := run_const s 0
  have rq : q.nextRand = 0 := hq.rand
  have hx : Known base q xs := known_shares q 0 (by decide)
  have left : Known base q (xs.take a) := fun j h => hx j (List.mem_of_mem_take h)
  have right : Known base q (xs.drop a) := fun j h => hx j (List.mem_of_mem_drop h)
  have ld : (xs.drop a).length = b := by rw [List.length_drop]; omega
  obtain ⟨us,u,_,eu,hu,ku,lu,_,_⟩ := run_first (z := z) hc (show a ≤ n by omega)
    hq.last vq left (by rw [List.length_take]; omega) (by rw [rq,← hN]; omega)
  have room : base + u.nextRand + d.randCount ≤ N := by
    rw [hu.rand,rq,← hN,cost,Nat.zero_add,Nat.add_assoc base,
      Nat.add_right_comm c.randCount,← Nat.add_assoc (c.randCount + d.randCount)]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  obtain ⟨vs,v,ev,hv⟩ := run_call d hd.wf hd.ports (right.keep hu) ld room
  have kv := hv.known (right.keep hu) ld room
  let ws := List.replicate a z ++ vs
  have kw : Known base v ws := Known.append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨(hu.trans hv.step).valid hq.last,fun x =>
      ((hu.trans hv.step).old x _ hq.last).trans (vq x)⟩)) kv
  have lw : ws.length = n := by simp [ws,hv.len,hn]
  obtain ⟨ds,t,_,_,et,ht,lt,low,prod⟩ := core_equations kind (show a ≤ n by omega)
    (ku.keep hv.step) kw lu lw (by rw [hv.step.rand,hu.rand,rq,← hN]; omega)
  let body := op.node (N := 1*n+r) n c d
  have run : body.run' = ([ds],t) := (bind_run eq).trans
    (bind_run ((bind_run eu).trans ((bind_run ev).trans et) :
      op.merge base z n c d xs q = (ds,t)))
  let G := (MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)
  let wire := resolve (1*n+r) body.run'.2.size
  have readW (j : WireId) (x : Fin 1 → Words n k) (ρ : Words r k) :
      G.wire (wire j) x ρ = valAt t (inputs x ρ) j :=
    (wire_val (o := n) body x ρ j).trans (by rw [run])
  let w (i : Fin b) := wire (vs.getD i.val 0)
  let L (x : Fin 1 → Words n k) (ρ : Words r k) (i : Fin b) :=
    BCZ.read u us (inputs x ρ) (f i)
  have vw (x : Fin 1 → Words n k) (ρ : Words r k) (i : Fin b) :
      G.wire (w i) x ρ = ports b v vs (inputs x ρ) i :=
    (readW _ x ρ).trans (ht.old _ _ (read_valid hv.valid hv.len i))
  have suffix (y : Words N k) (i : Fin b) :
      BCZ.read v ws y (f i) = ports b v vs y i := by
    rw [read_get _ _ _ _ ((f i).isLt.trans_eq lw.symm)]
    unfold ws
    rw [List.getElem_append_right (by simp [hf]),List.getElem_eq_getD,
      List.length_replicate,hf,Nat.add_sub_cancel_left]
    rfl
  have inp (x : Fin 1 → Words n k) (ρ : Words r k) :
      ports b u (xs.drop a) (inputs x ρ) = fun i => x 0 (f i) := by
    funext i
    refine Eq.trans ?_ (read_shares u x ρ 0 (f i))
    change BCZ.read u (xs.drop a) (inputs x ρ) i = BCZ.read u xs (inputs x ρ) (f i)
    rw [read_get _ _ _ _ (i.isLt.trans_eq ld.symm),List.getElem_drop,
      read_get _ _ _ _ ((f i).isLt.trans_eq lx.symm)]
    rfl
  refine RightBlock.not_isSNI (f := f) (w := w) (L := L) (G := G) ⟨?_,?_,?_,?_⟩
    unif hb (by omega) hk
  · intro x ρ
    refine (congrArg xorSum (funext (vw x ρ))).trans ?_
    have h := hv.decode hd.correct (inputs x ρ)
    exact h.trans (congrArg (addEncoding b (BitVec k)).decode (inp x ρ))
  · intro x ρ i
    refine (congrArg PINILimits.par (output_read run lt x ρ 0 (f i))).trans ?_
    rw [low _ _ (by rw [hf]; omega),read_keep hv.step ku.valid lu,suffix]
    exact congrArg (fun q => PINILimits.par (L x ρ i) ^^ PINILimits.par q) (vw x ρ i).symm
  · intro ρ y hy
    obtain ⟨τ,hτ⟩ := realize_zero ud y hy
    obtain ⟨σ,hs,hm⟩ := put u (by rw [hu.rand,rq]; omega : u.nextRand + d.randCount ≤ r) ρ τ
    refine ⟨σ,funext fun i => ku.read lu hs (f i),fun i => ?_⟩
    refine (vw 0 σ i).trans ?_
    rw [hv.out,value,inp,hm]
    exact congrFun hτ i
  intro i j hij
  obtain ⟨l,hl⟩ := prod (f i) (f j) (f.injective.ne hij)
  refine ⟨wire l,fun x ρ => ?_⟩
  refine (readW l x ρ).trans ?_
  rw [hl,read_keep hv.step ku.valid lu,suffix]
  exact congrArg (fun q => L x ρ i &&& q) (vw x ρ j).symm

private theorem uniform_zero {op : Core k} (sound : op.Sound) (n : ℕ) :
    HasUniformOutput ((op.circuit n).toGadget (wordInterp k)) 0 0 (xorEncoding n k) 0 := by
  have h := Core.uniform sound n 0
  rw [show (addEncoding n (BitVec k)).decode ((0 : Fin 1 → Words n k) 0) = 0 from
    by simp [addEncoding]] at h
  exact h

/-- The right block gives an upper bound on the strong order. -/
theorem Core.sni_limit {op : Core k} (sound : op.Sound) (kind : op = dense k ∨ op = sparse k)
    (hn : 3 ≤ n) (hk : 1 ≤ k) : ¬ IsSNI ((op.circuit n).toGadget (wordInterp k)) (n-n/2) := by
  have h := uniform_zero sound n
  rw [Core.circuit, Core.body, dite_eq_left (show 2 ≤ n by omega)] at h ⊢
  exact node_limit kind (Core.spec sound (n/2)).2.2 (Core.spec sound (n-n/2)).2.2
    (uniform_zero sound _) (by omega) (by omega) (by omega) hk (treeSum_split _ (by omega)) h

/-- Exact domain of full-order SNI for either direct implementation. -/
theorem Core.sni_iff {op : Core k} (sound : op.Sound) (kind : op = dense k ∨ op = sparse k)
    (n : ℕ) : IsSNI ((op.circuit n).toGadget (wordInterp k)) (n-1) ↔ n ≤ 2 ∨ k = 0 := by
  constructor
  · intro h
    by_contra! he
    exact Core.sni_limit sound kind (by omega : 3 ≤ n) (by omega) (h.mono (by omega))
  rintro (hn | rfl)
  · by_cases h : 2 ≤ n
    · exact (Core.one_sni sound h).mono (by omega)
    rw [show n-1 = 0 by omega]
    exact isSNI_zero _
  intro P O _
  refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise ?_⟩
  intro _ _ _ _
  funext _
  exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim

end Masking.PINIConv.Direct

namespace Masking.PINIConv

/-- Full-order SNI of the dense direct tree. -/
theorem piniRecA2B_isSNI_iff (n k : ℕ) :
    IsSNI ((piniRecA2B n k).toGadget (wordInterp k)) (n-1) ↔ n ≤ 2 ∨ k = 0 :=
  Direct.Core.sni_iff (Direct.dense_sound k) (.inl rfl) n

/-- Full-order SNI of the sparse direct tree. -/
theorem sparseRecA2B_isSNI_iff (n k : ℕ) :
    IsSNI ((sparseRecA2B n k).toGadget (wordInterp k)) (n-1) ↔ n ≤ 2 ∨ k = 0 :=
  Direct.Core.sni_iff (Direct.sparse_sound k) (.inr rfl) n

end Masking.PINIConv
