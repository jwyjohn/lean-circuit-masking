/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.CrossWire

/-!
# Lowest output bits and products in the two direct adders

Both propagate layers emit XOR gates on the entire right block.
The shifted carry never contributes to the lowest bit.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Word BCZ CGV Coron PINIJoined PINIModQ PINILimits

variable {k N n a base : ℕ} {s : Word.State k N} {xs ys : List WireId}

private def start (sparseMode : Bool) (a : ℕ) (xs ys : List WireId) :
    BuildM (wordSignature k) N (List WireId) :=
  if sparseMode then propagate a xs ys else xorSharesM xs ys

private theorem start_run (mode : Bool) (ha : a ≤ n)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand ≤ N) :
    ∃ ps p g, start mode a xs ys s = (ps,p) ∧ Step s p g 0 0 ∧ Known base p ps ∧
      ps.length = n ∧ ∀ x (i : Fin n), a ≤ i.val →
        BCZ.read p ps x i = BCZ.read s xs x i ^^^ BCZ.read s ys x i := by
  cases mode with
  | false =>
    obtain ⟨ps,p,ep,hp,kp,lp,_,_⟩ := part_xor s xs ys hx hy lx ly hr
    obtain ⟨_,_,ep',_,_,_,vp,_⟩ := run_xorShares s xs ys hx.valid hy.valid lx ly
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ep.symm.trans ep')
    exact ⟨_,_,_,ep,hp,kp,lp,fun x i _ => vp x i⟩
  | true =>
    have kx : Known base s (xs.drop a) := fun j h => hx j (List.mem_of_mem_drop h)
    have ky : Known base s (ys.drop a) := fun j h => hy j (List.mem_of_mem_drop h)
    have dx : (xs.drop a).length = n-a := by simp [lx]
    have dy : (ys.drop a).length = n-a := by simp [ly]
    obtain ⟨ts,p,ep,hp,kp,lp,_,_⟩ := part_xor s _ _ kx ky dx dy hr
    obtain ⟨_,_,ep',_,_,_,vp,_⟩ := run_xorShares s _ _ kx.valid ky.valid dx dy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ep.symm.trans ep')
    have kl : Known base s (xs.take a) := fun j h => hx j (List.mem_of_mem_take h)
    have ll : (xs.take a).length = a := by simp [lx,ha]
    have len : (xs.take a ++ ts).length = n := by rw [List.length_append,ll,lp]; omega
    refine ⟨_,_,_,bind_run ep,hp,(kl.keep hp).append kp,len,fun x i hi => ?_⟩
    let j : Fin (n-a) := ⟨i.val-a,by omega⟩
    have eq := vp x j
    rw [read_get _ _ _ _ (j.isLt.trans_eq lp.symm),
      read_get _ _ _ _ (j.isLt.trans_eq dx.symm), read_get _ _ _ _ (j.isLt.trans_eq dy.symm),
      List.getElem_drop, List.getElem_drop] at eq
    rw [read_get _ _ _ _ (i.isLt.trans_eq len.symm), List.getElem_append_right (by omega),
      read_get _ _ _ _ (i.isLt.trans_eq lx.symm), read_get _ _ _ _ (i.isLt.trans_eq ly.symm)]
    simpa only [ll,j,Nat.add_sub_of_le hi] using eq

/-- The two cores have identical low-bit and cross-product equations on the suffix. -/
theorem core_equations {op : Core k} (kind : op = dense k ∨ op = sparse k) (ha : a ≤ n)
    (hx : Known base s xs) (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand + prefixRand n k ≤ N) :
    ∃ zs t g d, op.run base a xs ys s = (zs,t) ∧ Step s t g (prefixRand n k) d ∧
      zs.length = n ∧ (∀ x (i : Fin n), a ≤ i.val → par (BCZ.read t zs x i) =
        (par (BCZ.read s xs x i) ^^ par (BCZ.read s ys x i))) ∧
      ∀ i j : Fin n, i ≠ j → ∃ w, ∀ x, valAt t x w = BCZ.read s xs x i &&& BCZ.read s ys x j := by
  let m := ksRounds k - 1
  have er : prefixRand n k =
      n * (n - 1) / 2 + m * (3 * (n * (n - 1) / 2)) + n * (n - 1) / 2 := rfl
  obtain ⟨mode,hm⟩ : ∃ mode, op.run (N := N) base a xs ys = (do
      let ps ← start mode a xs ys
      let gs ← iswMulM base xs ys
      let ds ← compactLoopM base m 1 ps gs
      let cs ← shlSharesM ds
      xorSharesM ps cs) := by
    rcases kind with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨ps,p,_,ep,hp,kp,lp,vp⟩ := start_run mode ha hx hy lx ly (by omega)
  have room : base + p.nextRand + n * (n-1) / 2 ≤ N := by rw [hp.rand]; omega
  obtain ⟨gs,g,eg,hg,kg,lg,_,_⟩ := part_isw p xs ys (hx.keep hp) (hy.keep hp) lx ly room
  obtain ⟨ds,u,eu,hu,kd,ld,_,_⟩ := compactLoop_transfer m 0 g ps gs (kp.keep hg) kg lp lg
    (by rw [hg.rand,hp.rand]; omega)
  obtain ⟨cs,v,ev,hv,kc,lc,vv,_⟩ := run_shlShares u ds kd.valid ld
  have keep := (hg.trans hu).trans hv
  obtain ⟨zs,t,et,ht,_,lt,vt,_⟩ := run_xorShares v ps cs (keep.keep kp.valid) kc lp lc
  rw [hm]
  refine ⟨zs,t,_,_,(bind_run ep).trans ((bind_run eg).trans ((bind_run eu).trans
    ((bind_run ev).trans et))), ((hp.trans keep).trans ht).cast rfl (by omega) rfl,lt,
    fun x i hi => ?_, fun i j hij => ?_⟩
  · rw [vt,read_keep keep kp.valid lp,vp x i hi,vv,par_xor,par_xor]
    simp [par,BitVec.getLsbD_shiftLeft]
  obtain ⟨w,hw,vw⟩ := cross_wire (hp.keep hx.valid) (hp.keep hy.valid) lx ly room eg i j hij
  refine ⟨w,fun x => ?_⟩
  rw [((hu.trans hv).trans ht).old _ _ hw,vw,read_keep hp hx.valid lx,read_keep hp hy.valid ly]

end Masking.PINIConv.Direct
