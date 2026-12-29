/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RecSampling
import Masking.Tools.FastCheck.Circuit

/-! # Input ports, independent expansions and the ordered arithmetic outputs -/

open Masking Masking.PINIConv
open Cslib.Circuits Masking.Word Masking.BCZ Masking.Coron Masking.CGV

namespace MaskingTest.Review.P2d

private def randomOutput : Rec.Circuit 1 2 :=
  ⟨1, 1, 0, .empty, Sum.inr, fun _ _ => some (.input 0)⟩

example : randomOutput.WellFormed ∧ ReadsRands randomOutput ∧ ¬randomOutput.Complete := by
  refine ⟨fun _ _ => rfl, fun j => ⟨j, rfl⟩, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := h (.inl (0, 0))
  cases hi

example : resolve 1 0 1 = none ∧
    (Rec.call 0 randomOutput [1] (BuildState.empty _ 1)).2.ok = true ∧
    (Rec.call 0 randomOutput [1] (BuildState.empty _ 1)).1 = [0] := by decide

private def checkOutput (d k : ℕ) : Bool :=
  [recB2A (d + 1) k, xorRecB2A (d + 1) k].all fun c =>
    (List.range 5).all fun a =>
      let x := fun (_ : Fin 1) (i : Fin (d + 1)) => BitVec.ofNat k (3 * a + i.val)
      let tape := fun i => BitVec.ofNat k ((i + 1) * (a + 1) + i / 2)
      let row := FastCheck.execute c (wordInterp k) x (fun i => tape i.val)
      let rs := (List.range d).map tape
      (List.ofFn fun i => row.read (c.out 0 i)) == (xorSum (x 0) + rs.sum) :: rs.map Neg.neg

#guard (List.range 6).all fun d => [0, 1, 2, 4, 9, 17, 32].all (checkOutput d)

private def constants {n k : ℕ} (c : Rec.Circuit n k) : ℕ :=
  c.countOps fun op => match op with | .const _ => true | _ => false

#guard (List.range 7).all fun n => [1, 3, 4, 32].all fun k =>
  let extra := if 2 ≤ n then 1 else 0
  constants (recA2B n k) == 2 * (n - 1) &&
  constants (recB2A n k) == 2 * (n - 1 + extra) &&
  constants (xorRecA2B n k) == n - 1 &&
  constants (xorRecB2A n k) == n - 1 + extra

/-- The first refresh precedes the right child. Its random ports precede every
random port of the second refresh, including when the right child is a leaf. -/
theorem refresh_ports {n m k N base : ℕ} {s u v : Word.State k N}
    {xs us ys zs pad : List WireId} {c : Rec.Circuit m k}
    (left : Rec.Trace base (fullRefresh n k) s u xs us)
    (right : Rec.Trace base c u v ys zs)
    (i j : Fin (fullRefresh n k).randCount) :
    ∃ a b, (fullRefresh n k).src a = .inr i ∧ (fullRefresh n k).src b = .inr j ∧
      Rec.source base (fullRefresh n k) xs s a < Rec.source base (fullRefresh n k) pad v b := by
  obtain ⟨a, ha⟩ := fullRefresh_readsRands n k i
  obtain ⟨b, hb⟩ := fullRefresh_readsRands n k j
  refine ⟨a, b, ha, hb, ?_⟩
  simp only [Rec.source, ha, hb, right.step.rand, left.step.rand]
  change base + s.nextRand + i.val <
    base + (s.nextRand + (fullRefresh n k).randCount + c.randCount) + j.val
  omega

/-- For either sound adder the first d tape words determine every output in order. -/
theorem ordered_output {k : ℕ} {op : Rec.Adder k} (sound : op.Sound)
    (d : ℕ) (x : Fin 1 → Words (d + 1) k) (ρ : Words (recB2ARand (d + 1) k) k) :
    ∃ h : d ≤ recB2ARand (d + 1) k,
      let r := fun i : Fin d => ρ (Fin.castLE h i)
      List.ofFn (((op.b2a (d + 1)).toGadget (wordInterp k)).output x ρ 0) =
        (xorSum (x 0) + ∑ i, r i) :: List.ofFn (fun i => -r i) := by
  let s := BuildState.empty (wordSignature k) (1 * (d + 1) + recB2ARand (d + 1) k)
  by_cases hd : d = 0
  · subst d
    have e : (op.b2aBody 1).run' = ([shareIds 1 0], s) := by
      rw [Rec.Adder.b2aBody, ite_eq_right (by decide)]
      rfl
    refine ⟨Nat.zero_le _, ?_⟩
    refine (output_list e (by simp [shareIds] : (shareIds 1 0).length = 1) x ρ 0).trans ?_
    refine (map_shares s x ρ 0).trans ?_
    simp [xorSum, List.ofFn_succ]
  have hn : 2 ≤ d + 1 := by omega
  have count : recB2ARand (d + 1) k = d +
      (recA2BRand (d + 1) k + ksAddRand (d + 1) (ksRounds k)) + ksB2ALayers (d + 1) * d := by
    rw [recB2ARand, ite_eq_left hn, Nat.add_sub_cancel]
  have h : d ≤ recB2ARand (d + 1) k := by omega
  refine ⟨h, ?_⟩
  let base : ℕ := randId 1 (d + 1) 0
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have room : base + u.nextRand + recB2ARand (d + 1) k ≤
      1 * (d + 1) + recB2ARand (d + 1) k := by rw [ur]; exact le_rfl
  obtain ⟨rs, ns, v, w, ev, ew, hw, kr, lr, hv, ln, tr⟩ :=
    B2A.run_masks (base := base) (n := d) u hu.last vu (by omega)
  have hx : Known base u (shareIds (d + 1) 0) := known_shares u 0 (by decide)
  obtain ⟨ys, y, _, ey, hy, val⟩ := Rec.Adder.run_addMasks (n := d + 1) sound
    (hw.valid hu.last) (fun a => (hw.old _ _ hu.last).trans (vu a))
    (hx.keep hw) (by simp [shareIds]) kr (by rw [lr]) (by rw [hw.rand]; omega)
  obtain ⟨a, t, et, ht, _, va⟩ := B2A.run_recombine (base := base)
    (ksB2ALayers (d + 1)) y ys val.known.valid val.len (by rw [hy.rand, hw.rand]; omega)
  have body : (op.b2aBody (d + 1)).run' = ([a :: ns], t) := by
    rw [Rec.Adder.b2aBody, ite_eq_left hn, Nat.add_sub_cancel]
    exact (bind_run eu).trans (bind_run
      ((bind_run ev).trans ((bind_run ew).trans ((bind_run ey).trans (bind_run et)))))
  have raw : masks d base u (inputs x ρ) = fun i => ρ (Fin.castLE h i) := by
    funext i
    unfold masks
    rw [ur]
    exact valAt_rand u x ρ (Fin.castLE h i)
  refine (output_list body (by simp [ln] : (a :: ns).length = d + 1) x ρ 0).trans ?_
  rw [List.map_cons, (hy.trans ht).map hv, tr.neg, va, val.val, total_keep hw hx.valid,
    ← total_shares u x ρ 0, tr.raw, raw, List.sum_ofFn]
  rfl

end MaskingTest.Review.P2d
