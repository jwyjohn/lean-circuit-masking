/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Conversion
public import Masking.Gadgets.CGV14.Ripple

/-!
# The two additions of Coron, Großschädl and Vadnala are not SNI

The last layer of the secure addition gives the output share `z i = (x i ⊕ y i) ⊕ u i`.
For `k ≥ 2`, the share `u i` is a word after a shift to the left. For `k = 1` the loop has no step,
and `u i` stays at its start value zero. In the two cases the bit 0 of `u i` is zero, and the bit 0 of
`z i` is the bit 0 of `x i ⊕ y i`. One output share gives data about the input shares with the
index `i`.

The ripple-carry addition has the same property. Its carry word starts with zero, and each step writes
a word after a shift to the left by at least one bit.

* `Masking.secAdd_not_isSNI`: the secure addition is not 1-SNI for `1 ≤ n` and `1 ≤ k`.
* `Masking.secAddRipple_not_isSNI`: the same for the ripple-carry addition.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace CGV

open Word BCZ Coron

variable {k N base n : ℕ} {z : WireId}

/-- The loop returns shares with the bit 0 equal to zero. -/
private theorem carry_bit (m : ℕ) (s : Word.State k N) (us as ws : List WireId) (hu : Valid s us)
    (ha : Valid s as) (hw : Valid s ws) (lu : us.length = n) (la : as.length = n)
    (lw : ws.length = n) (hr : base + s.nextRand + m * (n * (n - 1) / 2) ≤ N) (x : Words N k)
    (h : ∀ i : Fin n, (BCZ.read s us x i).getLsbD 0 = false) (i : Fin n) :
    (BCZ.read (secCarryM base as ws m us s).2 (secCarryM base as ws m us s).1 x i).getLsbD 0 =
      false := by
  induction m generalizing s us with
  | zero => exact h i
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨ps, p, ep, hp, hps, lp, _⟩ := run_isw (base := base) s hu ha lu la (by omega)
    obtain ⟨qs, q, eq, hq, hqs, lq, _⟩ := run_xorShares p ps ws hps (hp.keep hw) lp lw
    obtain ⟨rs, r, er, hr', hrs, lr, vr, _⟩ := run_shlShares q qs hqs lq
    have hs := (hp.trans hq).trans hr'
    rw [carry_run ep eq er]
    refine ih r rs hrs (hs.keep ha) (hs.keep hw) lr (by rw [hs.rand]; omega) fun j => ?_
    rw [vr]
    simp

/-- The bit 0 of an output share of the secure addition. -/
theorem secAdd_bit (s : Word.State k N) (xs ys : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Valid s xs) (hy : Valid s ys) (lx : xs.length = n)
    (ly : ys.length = n) (hr : base + s.nextRand + secAddRand n k ≤ N) (x : Words N k)
    (i : Fin n) :
    (BCZ.read (secAddM base z xs ys s).2 (secAddM base z xs ys s).1 x i).getLsbD 0 =
      (BCZ.read s xs x i ^^^ BCZ.read s ys x i).getLsbD 0 := by
  unfold secAddRand at hr
  obtain ⟨ws, p, ep, hp, hws, lw, _⟩ := run_isw (base := base) s hx hy lx ly (by omega)
  obtain ⟨as, q, eq, hq, has, la, va, _⟩ :=
    run_xorShares p xs ys (hp.keep hx) (hp.keep hy) lx ly
  have hpq := hp.trans hq
  have l₀ : (List.replicate xs.length z).length = n := by simpa using lx
  have v₀ := valid_replicate (hpq.valid hz) xs.length
  have hr₀ : base + q.nextRand + (k - 1) * (n * (n - 1) / 2) ≤ N := by rw [hpq.rand]; omega
  obtain ⟨us, r, er, hr', hus, lu, _⟩ :=
    run_carry (base := base) (k - 1) q _ as ws v₀ has (hq.keep hws) l₀ la lw hr₀
  obtain ⟨zs, t, et, ht, hzs, lz, vt, _⟩ := run_xorShares r as us (hr'.keep has) hus la lu
  have bit := carry_bit (base := base) (k - 1) q _ as ws v₀ has (hq.keep hws) l₀ la lw hr₀ x
    (fun j => by
      rw [read_get _ _ _ _ (j.isLt.trans_eq l₀.symm), List.getElem_replicate, hpq.old _ _ hz, vz]
      simp) i
  rw [er] at bit
  rw [secAdd_run ep eq er et]
  change (BCZ.read t zs x i).getLsbD 0 = _
  rw [vt, BitVec.getLsbD_xor, bit, read_keep hr' has la, va, read_keep hp hx lx,
    read_keep hp hy ly, Bool.xor_false]

/-- The bit 0 of an output share of the circuit is the bit 0 of the XOR of two input shares. -/
theorem secAdd_output_bit (n k : ℕ) (x : Fin 2 → Fin n → BitVec k)
    (ρ : Fin (secAddRand n k) → BitVec k) (i : Fin n) :
    (((secAdd n k).toGadget (wordInterp k)).output x ρ 0 i).getLsbD 0 =
      (x 0 i ^^^ x 1 i).getLsbD 0 := by
  let s := BuildState.empty (wordSignature k) (2 * n + secAddRand n k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have hl (i : ℕ) : (shareIds n i).length = n := by simp [shareIds]
  have hx := valid_shares u 0 (by decide : 0 < 2)
  have hy := valid_shares u 1 (by decide : 1 < 2)
  have hr : randId 2 n 0 + u.nextRand + secAddRand n k ≤ 2 * n + secAddRand n k := by
    rw [show u.nextRand = 0 from hu.rand]
    exact le_rfl
  obtain ⟨ds, t, et, _, _, ld, _⟩ :=
    run_secAdd u (shareIds n 0) (shareIds n 1) hu.last vu hx hy (hl 0) (hl 1) hr
  have bit := secAdd_bit u (shareIds n 0) (shareIds n 1) hu.last vu hx hy (hl 0) (hl 1) hr
    (inputs x ρ) i
  rw [et] at bit
  have eb : (secAddBody n k).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  refine (congrArg (·.getLsbD 0) (output_read eb ld x ρ 0 i)).trans (bit.trans ?_)
  exact congrArg (·.getLsbD 0) (congrArg₂ (· ^^^ ·) (read_shares u x ρ 0 i) (read_shares u x ρ 1 i))

/-! ### The ripple-carry addition -/

/-- The loop of the ripple-carry addition returns shares with the bit 0 equal to zero. -/
private theorem ripple_bit (m j : ℕ) (hj : j + m < k ∨ m = 0) (s : Word.State k N)
    (xs ys cs acc : List WireId) (hx : Known base s xs) (hy : Known base s ys)
    (hc : Known base s cs) (ha : Known base s acc) (lx : xs.length = n) (ly : ys.length = n)
    (lc : cs.length = n) (la : acc.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) ≤ N) (x : Words N k)
    (h : ∀ i : Fin n, (BCZ.read s acc x i).getLsbD 0 = false) (i : Fin n) :
    (BCZ.read (rippleM base xs ys m j cs acc s).2 (rippleM base xs ys m j cs acc s).1 x i).getLsbD
      0 = false := by
  induction m generalizing j s cs acc with
  | zero => exact h i
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨as, p, ep, hp, kp, lp, _⟩ := part_bit (base := base) j (by omega) s xs hx lx (by omega)
    obtain ⟨bs, q, eq, hq, kq, lq, _⟩ := part_bit (base := base) j (by omega) p ys (hy.keep hp) ly
      (by rw [hp.rand]; omega)
    have hpq := hp.trans hq
    obtain ⟨cs', r, er, hr', kr, lr, _⟩ := part_maj q as bs cs (kp.keep hq) kq (hc.keep hpq) lp lq
      lc (by rw [hpq.rand]; omega)
    obtain ⟨ds, v, ev, hv, hds, lv, vv, _⟩ := run_unary (unary_shl (j + 1)) r cs' kr.valid lr
    have hpv := (hpq.trans hr').trans hv
    obtain ⟨acc', t, et, _, _, _, vt, _⟩ := run_xorShares v acc ds (ha.keep hpv).valid hds la lv
    obtain ⟨cs₂, acc₂, u, eu, hu, kc, ka, lc', la', _⟩ := part_step (base := base) j (by omega) s
      xs ys cs acc hx hy hc ha lx ly lc la (by omega)
    have e : rippleStepM base j xs ys cs acc s = ((cs', acc'), t) :=
      (bind_run ep).trans ((bind_run eq).trans ((bind_run er).trans
        ((bind_run ev).trans (bind_run et))))
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj (eu.symm.trans e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    rw [show rippleM base xs ys (m + 1) j cs acc s = rippleM base xs ys m (j + 1) cs₂ acc₂ u from
      bind_run eu]
    refine ih (j + 1) (by omega) u cs₂ acc₂ (hx.keep hu) (hy.keep hu) kc ka lc' la'
      (by rw [hu.rand]; omega) fun l => ?_
    rw [vt, vv, read_keep hpv ha.valid la, BitVec.getLsbD_xor, h l]
    simp

/-- The bit 0 of an output share of the ripple-carry addition is the bit 0 of the XOR of two input
shares. -/
theorem secAddRipple_output_bit (n k : ℕ) (x : Fin 2 → Fin n → BitVec k)
    (ρ : Fin (rippleRand n k) → BitVec k) (i : Fin n) :
    (((secAddRipple n k).toGadget (wordInterp k)).output x ρ 0 i).getLsbD 0 =
      (x 0 i ^^^ x 1 i).getLsbD 0 := by
  let s := BuildState.empty (wordSignature k) (2 * n + rippleRand n k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have hl (i : ℕ) : (shareIds n i).length = n := by simp [shareIds]
  have hx := known_shares u 0 (by decide : 0 < 2)
  have hy := known_shares u 1 (by decide : 1 < 2)
  have l₀ : (List.replicate (shareIds n 0).length (2 * n + rippleRand n k)).length = n := by
    simp [shareIds]
  have k₀ : Known (randId 2 n 0) u
      (List.replicate (shareIds n 0).length (2 * n + rippleRand n k)) :=
    known_const (v := 0) fun j hj => by
      rw [List.eq_of_mem_replicate hj]
      exact ⟨hu.last, vu⟩
  have hr : randId 2 n 0 + u.nextRand + (k - 1) * (3 * (n * (n - 1) / 2)) ≤
      2 * n + rippleRand n k := by
    rw [show u.nextRand = 0 from hu.rand]
    exact le_rfl
  obtain ⟨cs, v, ev, hv, kv, lv, _⟩ := part_ripple (k - 1) 0 (by omega) u (shareIds n 0)
    (shareIds n 1) _ _ hx hy k₀ k₀ (hl 0) (hl 1) l₀ l₀ hr
  have vz : valAt u (inputs x ρ) (2 * n + rippleRand n k) = 0 := vu _
  have bit := ripple_bit (k - 1) 0 (by omega) u (shareIds n 0) (shareIds n 1) _ _ hx hy k₀ k₀
    (hl 0) (hl 1) l₀ l₀ hr (inputs x ρ) (fun j => by
      rw [read_get _ _ _ _ (j.isLt.trans_eq l₀.symm), List.getElem_replicate, vz]
      simp) i
  rw [ev] at bit
  obtain ⟨as, w, ew, hw, has, lw, vw, _⟩ := run_xorShares v (shareIds n 0) (shareIds n 1)
    (hv.keep hx.valid) (hv.keep hy.valid) (hl 0) (hl 1)
  obtain ⟨ds, t, et, _, _, ld, vt, _⟩ := run_xorShares w as cs has (hw.keep kv.valid) lw lv
  have eb : (secAddRippleBody n k).run' = ([ds], t) :=
    (bind_run eu).trans (bind_run ((bind_run ev).trans ((bind_run ew).trans et)))
  refine (congrArg (·.getLsbD 0) (output_read eb ld x ρ 0 i)).trans ?_
  rw [vt, vw, read_keep hw kv.valid lv, read_keep hv hx.valid (hl 0), read_keep hv hy.valid (hl 1),
    BitVec.getLsbD_xor, bit, Bool.xor_false]
  exact congrArg (·.getLsbD 0) (congrArg₂ (· ^^^ ·) (read_shares u x ρ 0 i) (read_shares u x ρ 1 i))

/-- A gadget is not 1-SNI if the bit 0 of an output share is the bit 0 of the XOR of two input
shares. -/
private theorem not_isSNI_of_bit {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
    (G : Gadget (Fin 2) (Fin 1) n n (BitVec k) R W) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bit : ∀ x ρ (i : Fin n), (G.output x ρ 0 i).getLsbD 0 = (x 0 i ^^^ x 1 i).getLsbD 0) :
    ¬ IsSNI G 1 := by
  intro h
  let i : Fin n := ⟨0, hn⟩
  let ρ : R := Classical.arbitrary R
  have sim := h.simulatable_outputs {((0 : Fin 1), i)} (by simp)
  let x (b : BitVec k) : Fin 2 → Fin n → BitVec k := fun u _ => if u = 0 then b else 0
  obtain ⟨e, he⟩ := (sim (x 0) (x 1) (by intro _ _ h; simp at h)).exists_equiv
  have hw := congrFun (he ρ)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_singleton_self ((0 : Fin 1), i))⟩
  have hb := (bit (x 1) (e ρ) i).symm.trans ((congrArg (·.getLsbD 0) hw).trans (bit (x 0) ρ i))
  simp [x] at hb
  omega

end CGV

/-- The secure addition is not SNI for the order one: an output share gives the bit 0 of
`x i ⊕ y i`. -/
theorem secAdd_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((secAdd n k).toGadget (wordInterp k)) 1 :=
  CGV.not_isSNI_of_bit _ hn hk (CGV.secAdd_output_bit n k)

/-- The ripple-carry addition is not SNI for the order one: an output share gives the bit 0 of
`x i ⊕ y i`. -/
theorem secAddRipple_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((secAddRipple n k).toGadget (wordInterp k)) 1 :=
  CGV.not_isSNI_of_bit _ hn hk (CGV.secAddRipple_output_bit n k)

end Masking
