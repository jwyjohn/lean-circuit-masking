/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Conversion

/-!
# The secure addition of Coron, Großschädl and Vadnala is not SNI

The last layer of the secure addition gives the output share `z i = (x i ⊕ y i) ⊕ u i`.
The share `u i` is a shifted word. Thus the bit 0 of `u i` is zero, and the bit 0 of `z i` is the
bit 0 of `x i ⊕ y i`. One output share gives data about the input shares with the index `i`.

* `Masking.secAdd_not_isSNI`: the secure addition is not 1-SNI for `1 ≤ n` and `1 ≤ k`.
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
  have hi : i.val < ds.length := i.isLt.trans_eq ld.symm
  have h := congrArg (fun l => l[i.val]?) (output_list eb ld x ρ 0)
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some] at h
  refine (congrArg (·.getLsbD 0) ((Option.some.inj h).trans (read_get _ _ _ _ hi).symm)).trans
    (bit.trans ?_)
  exact congrArg (·.getLsbD 0) (congrArg₂ (· ^^^ ·) (read_shares u x ρ 0 i) (read_shares u x ρ 1 i))

end CGV

/-- The secure addition is not SNI for the order one: an output share gives the bit 0 of
`x i ⊕ y i`. -/
theorem secAdd_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((secAdd n k).toGadget (wordInterp k)) 1 := by
  intro h
  let i : Fin n := ⟨0, hn⟩
  have sim := h.simulatable_outputs {((0 : Fin 1), i)} (by simp)
  let x (b : BitVec k) : Fin 2 → Fin n → BitVec k := fun u _ => if u = 0 then b else 0
  obtain ⟨e, he⟩ := (sim (x 0) (x 1) (by intro _ _ h; simp at h)).exists_equiv
  have hw := congrFun (he fun _ => 0)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_singleton_self ((0 : Fin 1), i))⟩
  have h₀ := CGV.secAdd_output_bit n k (x 0) (fun _ => 0) i
  have h₁ := CGV.secAdd_output_bit n k (x 1) (e fun _ => 0) i
  have hb := h₁.symm.trans ((congrArg (·.getLsbD 0) hw).trans h₀)
  simp [x] at hb
  omega

end Masking
