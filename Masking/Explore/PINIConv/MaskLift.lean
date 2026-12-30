/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.MaskTree

/-!
# From a PINI child to a strong B2A

The refresh in the first operand absorbs all output requests to the
mask conversion. The proof uses the two separate operand budgets of
the prefix adder and the simulation of the fold given the total.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV Direct PINIModQ

namespace MaskTree

variable {d k N base z : ℕ} {c : Rec.Circuit d k} {s : Word.State k N}
  {xs rs : List WireId}

private theorem sum (hc : Child c) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = d+1) (kr : Known base s rs) (lr : rs.length = d)
    (hr : base + s.nextRand + (c.randCount + words k (d+1)) ≤ N) :
    ∃ ys t l, add c base z rs xs s = (ys,t) ∧
      Step s t (c.size + (d+1)*d + prefixGates (d+1) k) (c.randCount + words k (d+1)) l ∧
      Rec.MaskSum base (d+1) (c.randCount + words k (d+1)) s t rs xs ys := by
  unfold words at hr ⊢
  obtain ⟨ms,u,_,eu,hu,ku,lu,vu,su⟩ := run_first hc (show d ≤ d+1 by omega)
    hz vz kr lr (by omega)
  obtain ⟨ys,t,et,ht,kt,lt,vt,st⟩ :=
    prefix_transfer u ms xs ku (hx.keep hu) lu lx (by rw [hu.rand]; omega)
  refine ⟨ys,t,_,(bind_run eu).trans et,(hu.trans ht).cast
    (by rw [Nat.add_sub_cancel]) (Nat.add_assoc ..) rfl,kt,lt,fun x => ?_,fun P O hp h => ?_⟩
  · rw [vt,vu,total_keep hu hx.valid,add_comm]
  obtain ⟨Q,R,cr,hq,hr',cover⟩ := split_region s u t P hp
  obtain ⟨X,Y,cx,cy,tt⟩ := st R O hr' (by omega)
  have := Finset.card_union_le O X
  obtain ⟨A,ca,ma,ta⟩ := su Q (O ∪ X) hq (by omega)
  have join := KS.join_pick ta tt cover hx lx (O ∪ Y) Finset.Subset.rfl
  exact ⟨O ∪ Y,A,(Finset.card_union_le _ _).trans (by omega),by omega,ma,
    (join.mono (by rw [Finset.union_comm]) Finset.Subset.rfl).cast (Nat.add_assoc ..)⟩

private theorem execute (hc : Child c) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = d+1) (hr : base + s.nextRand + tape c ≤ N) :
    ∃ ds t l, run c base z xs s = (ds,t) ∧
      Step s t (d + (c.size + (d+1)*d + prefixGates (d+1) k) + (2*foldWords d + d))
        (tape c) l ∧ Valid t ds ∧ ds.length = d+1 ∧
      (∀ x, (ds.map (valAt t x)).sum = total s xs x) ∧
      Rec.Strong base (d+1) (tape c) s t xs ds := by
  unfold tape at hr
  obtain ⟨rs,ns,v,u,ev,eu,hu,kr,lr,hv,ln,tr⟩ :=
    B2A.run_masks (base := base) (n := d) s hz vz (by omega)
  obtain ⟨ys,w,_,ew,hw,hs⟩ := sum hc (hu.valid hz)
    (fun x => (hu.old _ _ hz).trans (vz x)) (hx.keep hu) lx kr lr (by rw [hu.rand]; omega)
  have room : base + w.nextRand + foldWords d ≤ N := by rw [hw.rand,hu.rand]; omega
  obtain ⟨a,t,et,ht,ha,va,sim⟩ := run_fold w ys hs.known.valid hs.len room
  refine ⟨a::ns,t,_,(bind_run ev).trans ((bind_run eu).trans ((bind_run ew).trans
    (bind_run et))),(hu.trans hw).trans ht,?_,by simp [ln],fun x => ?_,
    finish hs hx lx hu tr hv ln hw room ht ha va sim⟩
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ ha) ((hw.trans ht).keep hv j)
  rw [List.map_cons,List.sum_cons,va,hs.val,total_keep hu hx.valid,(hw.trans ht).map hv,
    tr.raw,tr.neg,List.sum_ofFn,List.sum_ofFn,Finset.sum_neg_distrib,add_neg_cancel_right]

/-- A well-formed mask conversion with ports for all random words needs
correctness on every tape and PINI at order `d-1`. The costs include the overhead. -/
theorem lift_spec (hc : Child c) :
    (lift c).WellFormed ∧ (lift c).Complete ∧
    Implements ((lift c).toGadget (wordInterp k)) (xorEncoding (d+1) k)
      (addEncoding (d+1) (BitVec k)) (fun s => s) ∧
    IsSNI ((lift c).toGadget (wordInterp k)) d ∧
    (lift c).size = c.size + (dense k).gates (d+1) + 2*(d + foldWords d) ∧
    (lift c).randCount = c.randCount + 3*ksRounds k*((d+1)*d/2) + d + foldWords d := by
  let s := BuildState.empty (wordSignature k) (1*(d+1) + tape c)
  obtain ⟨u,eu,hu,vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds,t,_,et,ht,hv,ld,vt,sim⟩ := execute hc hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
  have e : (body c).run' = ([ds],t) := (bind_run eu).trans (bind_run et)
  have ok := Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand,ur,Nat.zero_add]) hv ld
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build _ _ _ _ _ _,fun x ρ i => ?_,
    Rec.strong_top (by omega) _ e ld hu vu ht sim,?_,?_⟩
  · rw [Subsingleton.elim i 0]
    exact List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list e ld x ρ 0)).trans
      ((vt _).trans (total_shares u x ρ 0)))
  · change (body c).run'.2.size = _
    rw [e,ht.size,hu.size,Core.gates,Nat.add_sub_cancel]
    simp only [dense,Nat.sub_zero]
    have : s.size = 0 := rfl
    omega
  change tape c = _
  rw [tape,words_eq,Nat.add_sub_cancel]
  omega

end MaskTree

private theorem strongPair_spec (n k : ℕ) :
    let c := strongPairB2A n k
    let a := pairRecA2B (n-1) k
    c.WellFormed ∧ c.Complete ∧
    Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) ∧
    IsSNI (c.toGadget (wordInterp k)) (n-1) ∧
    c.size = (if 2 ≤ n then a.size + (dense k).gates n + 2*(n-1 + foldWords (n-1)) else 0) ∧
    c.randCount = a.randCount + 3*ksRounds k*(n*(n-1)/2) + (n-1) + foldWords (n-1) := by
  match n with
  | 0 | 1 =>
    simp only [strongPairB2A]
    refine ⟨piniRecB2A_wellFormed _ _,piniRecB2A_complete _ _,piniRecB2A_implements _ _,
      piniRecB2A_isSNI _ _,?_,?_⟩ <;>
      simp [piniRecB2A_size,piniRecB2AGates,piniRecB2A_randCount,piniRecB2ARand,
        (pairRecA2B_cost _ _).2,show pairCount 0 = 0 by decide,foldWords]
  | d+2 =>
    obtain ⟨hw,hc⟩ := pairRecA2B_valid (d+1) k
    simp only [strongPairB2A,ite_eq_left (show 2 ≤ d+2 by omega)]
    exact MaskTree.lift_spec
      ⟨hw,readsRands_of_complete hc,pairRecA2B_implements _ _,pairRecA2B_isPINI _ _ _⟩

/-- Valid outputs and complete input layout of the strong conversion. -/
theorem strongPairB2A_valid (n k : ℕ) :
    (strongPairB2A n k).WellFormed ∧ (strongPairB2A n k).Complete :=
  ⟨(strongPair_spec n k).1,(strongPair_spec n k).2.1⟩

/-- The negative tail cancels the masks added to the Boolean input. -/
theorem strongPairB2A_implements (n k : ℕ) :
    Implements ((strongPairB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := (strongPair_spec n k).2.2.1

/-- The SNI budget covers the entire circuit at order n minus one. -/
theorem strongPairB2A_isSNI (n k : ℕ) :
    IsSNI ((strongPairB2A n k).toGadget (wordInterp k)) (n-1) :=
  (strongPair_spec n k).2.2.2.1

/-- The conversion satisfies PINI at every order. -/
theorem strongPairB2A_isPINI (n k t : ℕ) :
    IsPINI ((strongPairB2A n k).toGadget (wordInterp k)) t :=
  (strongPairB2A_isSNI n k).isPINI_each_order t

/-- Probing security on private Boolean inputs. -/
theorem strongPairB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((strongPairB2A (n+1) k).toGadget (wordInterp k))
      (xorEncoding (n+1) k) n :=
  (strongPairB2A_isSNI (n+1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- Separate the child, the root and the arithmetic mask and recombination costs. -/
theorem strongPairB2A_cost (n k : ℕ) :
    let a := pairRecA2B (n-1) k
    (strongPairB2A n k).size =
      (if 2 ≤ n then a.size + (dense k).gates n + 2*(n-1 + foldWords (n-1)) else 0) ∧
    (strongPairB2A n k).randCount =
      a.randCount + 3*ksRounds k*(n*(n-1)/2) + (n-1) + foldWords (n-1) :=
  (strongPair_spec n k).2.2.2.2

end Masking.PINIConv
