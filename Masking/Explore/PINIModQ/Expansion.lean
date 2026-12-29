/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecA2B
public import Masking.Explore.PINIModQ.Tree
public import Masking.Explore.PINIModQ.Fold

/-!
# Expanding a child with a conditional value guarantee

Only the value predicate depends on the input range. The simulation
of the padded refresh uses SNI on all inputs to the child.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv

variable {n m k N base z q : ℕ} {s : Word.State k N} {xs : List WireId}

/-- The interface for a recursive call with a predicate on the input list and output XOR. -/
structure Block (F : List (BitVec k) → BitVec k → Prop) (c : Rec.Circuit m k) : Prop where
  /-- Each output selects a wire. -/
  wf : c.WellFormed
  /-- All input and tape coordinates occur. -/
  complete : c.Complete
  /-- The value predicate holds for every tape. -/
  value : ∀ x ρ i, F (List.ofFn (x 0)) (xorSum ((c.toGadget (wordInterp k)).output x ρ i))
  /-- Security is unconditional at the child order. -/
  secure : IsSNI (c.toGadget (wordInterp k)) (m - 1)

private theorem trim_requests {ys : List WireId} (len : ys.length = m)
    (hm : m ≤ n) (A : Finset (Fin n)) :
    ∃ B : Finset (Fin m), B.card ≤ A.card ∧
      ∀ j ∈ pick (ys ++ List.replicate (n - m) z) A, j ∈ pick ys B ∨ j = z := by
  let B := Finset.univ.filter fun i : Fin m => i.castLE hm ∈ A
  refine ⟨B, Finset.card_le_card_of_injOn (Fin.castLE hm)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val n) h)), ?_⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hi' : i.val < (ys ++ List.replicate (n - m) z).length := by
    simp only [List.length_append, len, List.length_replicate]
    omega
  rw [← List.getElem_eq_getD (h := hi')]
  by_cases h : i.val < m
  · rw [List.getElem_append_left (by omega), List.getElem_eq_getD]
    have hb : (⟨i.val, h⟩ : Fin m) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact Or.inl (mem_pick hb)
  · right
    rw [List.getElem_append_right (by omega), List.getElem_replicate]

/-- Expansion preserves any predicate on the child input list and decoded value.
The parent may ask for outputs up to its own budget. -/
theorem Block.expand {F : List (BitVec k) → BitVec k → Prop} {c : Rec.Circuit m k}
    (hc : Block F c) (hm : m ≤ n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = m)
    (hr : base + s.nextRand + (c.randCount + n * (n - 1) / 2) ≤ N) :
    ∃ ds t d, Rec.expand base z n c xs s = (ds, t) ∧
      Step s t (c.size + n * (n - 1)) (c.randCount + n * (n - 1) / 2) d ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, F (xs.map (valAt s x)) (total t ds x)) ∧
      Rec.Strong base n (c.randCount + n * (n - 1) / 2) s t xs ds := by
  have room : base + s.nextRand + c.randCount ≤ N := by omega
  obtain ⟨ys, u, eu, call⟩ := Rec.run_call c hc.wf (readsRands_of_complete hc.complete) hx lx room
  have zero (x) := (call.step.old x _ hz).trans (vz x)
  let pad := ys ++ List.replicate (n - m) z
  have lp : pad.length = n := by simp [pad, call.len, Nat.add_sub_of_le hm]
  have kp : Known base u pad := (call.known hx lx room).append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨call.step.valid hz, zero⟩))
  have avail : base + u.nextRand + (fullRefresh n k).randCount ≤ N := by
    change base + u.nextRand + n * (n - 1) / 2 ≤ N
    rw [call.step.rand]
    omega
  obtain ⟨ds, t, et, fresh⟩ := Rec.run_call _ (fullRefresh_wellFormed n k)
    (fullRefresh_readsRands n k) kp lp avail
  refine ⟨ds, t, _, (bind_run eu).trans et,
    (call.step.trans fresh.step).cast (by rw [fullRefresh_size]) rfl rfl,
    fresh.known kp lp avail, fresh.len, fun x => ?_, fun P O hp h => ?_⟩
  · have eq : xorSum (ports n t ds x) = xorSum (ports n u pad x) :=
      fresh.decode (fullRefresh_implements n k) x
    rw [total_eq _ _ fresh.len, eq, ← total_eq _ _ lp, total_append, total_replicate x (zero x),
      show total u ys x ^^^ 0 = total u ys x by simp, total_eq _ _ call.len,
      funext (call.out x), ← ports_list _ _ lx]
    exact hc.value (fun _ => ports m s xs x) (masks c.randCount base s x) 0
  obtain ⟨Q, R, cr, hq, hr', cover⟩ := split_region s u t P hp
  obtain ⟨A, _, ca, ta⟩ := fresh.sim (fullRefresh_isSNI n k) kp lp avail R O hr'
  obtain ⟨B, cb, sub⟩ := trim_requests (z := z) call.len hm A
  have tb : Transfer base u t _ (pick ys B) _ := ta.remove (by
    intro j hj
    exact (sub j hj).imp_right fun e => ⟨0, by rw [e]; exact zero⟩)
  obtain ⟨C, cc, _, tc⟩ := call.sim hc.secure hx lx room Q B hq
  have := ca (by omega)
  exact ⟨pick xs C, Finset.card_image_le.trans (by omega), fun _ hj => pick_mem lx hj,
    KS.join tc tb cover Finset.Subset.rfl⟩

end Masking.PINIModQ
