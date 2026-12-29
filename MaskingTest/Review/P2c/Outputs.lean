/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.B2ASecurity
import Masking.Explore.PINIJoined.GateBounds
import Masking.Tools.FastCheck.Decide

/-! # The ordered output shares and the first block of the random tape -/

open Masking Masking.PINIConv Masking.PINIJoined

namespace MaskingTest.Review.P2c

private def checkOutput (d k : ℕ) : Bool :=
  let c := ksB2A (d + 1) k
  (List.range 8).all fun a =>
    let x := fun (_ : Fin 1) (i : Fin (d + 1)) => BitVec.ofNat k (a + 3 * i.val)
    let tape := fun i => BitVec.ofNat k (5 * i + a)
    let row := FastCheck.execute c (wordInterp k) x (fun i => tape i.val)
    let ys := List.ofFn fun i => row.read (c.out 0 i)
    let rs := (List.range d).map tape
    ys == (xorSum (x 0) + rs.sum) :: rs.map Neg.neg

#guard (List.range 6).all fun d => [0, 1, 2, 3, 4, 9, 10, 32].all (checkOutput d)

private def withOne : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 (ksB2ARand 2 2) do
    let z ← Word.const 1
    let ys ← ksB2AM (randId 1 2 0) z 1 0 (shareIds 2 0)
    pure [ys]

#guard (withOne.toGadget (wordInterp 2)).output (fun _ _ => 0) (fun _ => 0) 0 1 == 1

example : IsNI ((a2bWires 1).toGadget (wordInterp 1)) 1 :=
  (wiring_isPINI 1 1).isNI

example : (a2bWires 1).randCount = 0 ∧
    xorSum (![0, 0] : Fin 2 → BitVec 1) = xorSum ![1, 1] := by decide

open Cslib.Circuits Word BCZ Coron CGV

/-- The first d tape entries supply all d masks, in order, for every input and tape. -/
theorem ksB2A_output (d k : ℕ) (x : Fin 1 → Words (d + 1) k)
    (ρ : Words (ksB2ARand (d + 1) k) k) :
    let h : d ≤ ksB2ARand (d + 1) k := by
      rw [ksB2ARand, ksCgvRand, Nat.add_sub_cancel]
      omega
    let r := fun i : Fin d => ρ (Fin.castLE h i)
    List.ofFn (((ksB2A (d + 1) k).toGadget (wordInterp k)).output x ρ 0) =
      (xorSum (x 0) + ∑ i, r i) :: List.ofFn (fun i => -r i) := by
  intro h r
  let s := BuildState.empty (wordSignature k) (1 * (d + 1) + ksB2ARand (d + 1) k)
  let base := randId 1 (d + 1) 0
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have room : base + u.nextRand + ksB2ARand (d + 1) k ≤
      1 * (d + 1) + ksB2ARand (d + 1) k := by rw [ur]; exact le_rfl
  conv at room =>
    lhs
    rhs
    rw [ksB2ARand, ksCgvRand, Nat.add_sub_cancel]
  rw [← Nat.add_assoc, ← Nat.add_assoc] at room
  have foldRoom := (Nat.le_add_right _ _).trans room
  obtain ⟨rs, ns, v, w, ev, ew, hw, kr, lr, hn, ln, tr⟩ :=
    B2A.run_masks (base := base) (n := d) u hu.last vu ((Nat.le_add_right _ _).trans foldRoom)
  have hx : Known base u (shareIds (d + 1) 0) := known_shares u 0 (by decide)
  obtain ⟨ys, y, ey, hy, ky, ly, vy, _⟩ := KS.add_masks w rs _ (hw.valid hu.last)
    (fun a => (hw.old _ _ hu.last).trans (vu a)) kr (hx.keep hw) lr (by simp [shareIds])
    (by rw [hw.rand, ← Nat.add_assoc base]; exact foldRoom)
  obtain ⟨a, t, et, ht, _, va⟩ :=
    B2A.run_recombine (base := base) (ksB2ALayers (d + 1)) y ys ky.valid ly
      (by rw [hy.rand, hw.rand, ← Nat.add_assoc base, ← Nat.add_assoc base]; exact room)
  have body : (ksB2ABody (d + 1) k).run' = ([a :: ns], t) := by
    have fold : ksB2AM base (1 * (d + 1) + ksB2ARand (d + 1) k + s.size)
        d (ksB2ALayers (d + 1)) (shareIds (d + 1) 0) u = (a :: ns, t) :=
      (bind_run ev).trans ((bind_run ew).trans ((bind_run ey).trans (bind_run et)))
    exact (bind_run eu).trans (bind_run fold)
  have raw : masks d base u (inputs x ρ) = r := by
    funext i
    unfold masks
    rw [ur]
    exact valAt_rand u x ρ (Fin.castLE h i)
  refine (output_list body (by simp [ln] : (a :: ns).length = d + 1) x ρ 0).trans ?_
  rw [List.map_cons, (hy.trans ht).map hn, tr.neg, va, vy, total_keep hw hx.valid,
    ← total_shares u x ρ 0, tr.raw, raw, List.sum_ofFn]
  rfl

example : Fintype.card ((addEncoding 0 (BitVec 1)).Sharing 0) = 1 ∧
    (ksB2A 0 1).randCount = 0 := by decide

/-- For a fixed input, even the empty sharing has uniform output on its decoder fibre. -/
theorem ksB2A_uniform (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (ksB2A n k).randCount → BitVec k =>
      (⟨((ksB2A n k).toGadget (wordInterp k)).output x ρ 0, ksB2A_implements n k x ρ 0⟩ :
        (addEncoding n (BitVec k)).Sharing (xorSum (x 0))) := by
  cases n with
  | succ d => exact ksB2A_isUniform_output (d + 1) k (by omega) x
  | zero =>
    apply isUniform_of_bijective
    constructor
    · intro a b _
      exact funext fun i => Fin.elim0 (show Fin 0 from i)
    · intro y
      exact ⟨fun _ => 0, Subtype.ext (funext fun i => Fin.elim0 i)⟩

end MaskingTest.Review.P2c
