/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PrefixGrid

/-!
# Separate dependence of the two child computations
-/

@[expose] public section

namespace Masking.PINIConv.Fixed

open Word BCZ Coron CGV Rec PINIJoined

variable {k N n a base z : ℕ} {x y : Words N k} {s t : Word.State k N}
  {xs ys : List WireId} {c : Circuit a k}

/-- Pointwise agreement implies agreement of input vectors. -/
theorem ports_eq (h : Equal x y s xs) (l : xs.length = n) :
    ports n s xs x = ports n s xs y := by
  funext i
  have hi := i.isLt.trans_eq l.symm
  unfold ports
  rw [← List.getElem_eq_getD (h := hi)]
  exact (h _ (List.getElem_mem hi)).2

/-- Equality of the vectors covers every stored entry. -/
theorem of_ports (v : Valid s xs) (l : xs.length = n) (h : ports n s xs x = ports n s xs y) :
    Equal x y s xs := by
  intro j hj
  refine ⟨v j hj,?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
  have a := congrFun h ⟨i,hi.trans_eq l⟩
  unfold ports at a
  simpa only [← List.getElem_eq_getD (h := hi)] using a

/-- A call with matching arguments and random inputs computes matching gates. -/
theorem call (h : Trace base c s t xs ys) (lx : xs.length = a) (hx : Equal x y s xs)
    (room : base+t.nextRand ≤ N) (tail : Tail base x y s t) :
    Pass x y s t ∧ Equal x y t ys := by
  have inp := ports_eq hx lx
  have rnd : masks c.randCount base s x = masks c.randCount base s y := by
    funext i
    have hi : base+s.nextRand+i.val < base+t.nextRand := by rw [h.step.rand]; omega
    have lt := hi.trans_le room
    rw [masks,masks,valAt_input _ _ _ lt,valAt_input _ _ _ lt]
    exact tail _ (Nat.le_add_right _ _) hi
  refine ⟨⟨⟨_,_,_,h.step⟩,fun i lo hi => ?_⟩,of_ports h.valid h.len ?_⟩
  · obtain ⟨w,hw⟩ := h.probe i (.inl ⟨lo,hi⟩)
    rw [hw,hw,value,value,inp,rnd]
  funext i
  rw [h.out,h.out,value,value,inp,rnd]

/-- The left child and its refresh ignore right inputs and right tape entries. -/
theorem first (hc : Direct.Child c) (hx : Known base s xs) (lx : xs.length = a)
    (zv : z < N+s.size) (zero : ∀ x, valAt s x z = 0)
    (run : Direct.first base z n c xs s = (ys,t))
    (hr : s.nextRand + (c.randCount+n*(n-1)/2) = t.nextRand)
    (room : base+t.nextRand ≤ N) (ok : t.ok = true)
    (h : Equal x y s xs) (tail : Tail base x y s t) :
    Pass x y s t ∧ Equal x y t ys := by
  obtain ⟨us,u,eu,hu⟩ := run_call c hc.wf hc.ports hx lx (by omega)
  have ru := hu.step.rand
  have le : u.nextRand ≤ t.nextRand := by omega
  obtain ⟨p,e⟩ := call hu lx h (by omega)
    (fun i l r => tail i l (r.trans_le (Nat.add_le_add_left le _)))
  have pad : Equal x y u (us ++ List.replicate (n-a) z) := by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact e j hj
    rw [List.eq_of_mem_replicate hj]
    exact p.keep ⟨zv,(zero x).trans (zero y).symm⟩
  have er : rowRefreshM base (us ++ List.replicate (n-a) z) u = (ys,t) :=
    (bind_run eu).symm.trans run
  have q := refresh (base := base) pad
  unfold Check at q
  rw [er] at q
  obtain ⟨l,r⟩ := q ok room (fun i hi => tail i (by omega))
  exact ⟨p.trans l,r⟩

end Masking.PINIConv.Fixed

namespace Masking.PINIConv.Grid

open Word BCZ Coron CGV Rec PINILimits

variable {n k a b r : ℕ}

/-- The wires in the left block see only the first parameter. -/
theorem left (ha : a < n) (s : Word.State k (1*(n+1)+r)) (p q q' : BitVec k) (ρ σ : Words r k) :
    Fixed.Equal (inputs (fun _ : Fin 1 => data n a p q) ρ)
      (inputs (fun _ : Fin 1 => data n a p q') σ) s ((shareIds (n+1) 0).take a) := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  simp [shareIds] at hi
  simp only [List.getElem_take,shareIds,List.getElem_map,List.getElem_range]
  let j : Fin (n+1) := ⟨i,by omega⟩
  refine ⟨valid_shares s 0 (by decide) _ (List.mem_map.mpr
    ⟨i,List.mem_range.mpr j.isLt,rfl⟩),?_⟩
  exact (valAt_share s (fun _ : Fin 1 => data n a p q) ρ 0 j).trans
    ((show data n a p q j = data n a p q' j from by
      simp [data,j,show i ≠ a by omega,show i ≠ n by omega]).trans
        (valAt_share s (fun _ : Fin 1 => data n a p q') σ 0 j).symm)

/-- The right block sees only the second parameter, with opposite changes at its ends. -/
theorem suffix (hn : a+b = n+1) (ha : 1 ≤ a)
    (s : Word.State k (1*(n+1)+r)) (p q : BitVec k) (ρ : Words r k) :
    ports b s ((shareIds (n+1) 0).drop a) (inputs (fun _ : Fin 1 => data n a p q) ρ) =
      right b q := by
  funext i
  let j : Fin (n+1) := ⟨a+i.val,by omega⟩
  have ld : ((shareIds (n+1) 0).drop a).length = b := by simp [shareIds]; omega
  have lx : (shareIds (n+1) 0).length = n+1 := by simp [shareIds]
  refine Eq.trans ?_ ((read_shares s (fun _ : Fin 1 => data n a p q) ρ 0 j).trans ?_)
  · change BCZ.read s _ _ i = BCZ.read s (shareIds (n+1) 0) _ j
    rw [read_get _ _ _ _ (i.isLt.trans_eq ld.symm),List.getElem_drop,
      read_get _ _ _ _ (j.isLt.trans_eq lx.symm)]
  simp only [data,right,j]
  split_ifs <;> first | omega | rfl

end Masking.PINIConv.Grid
