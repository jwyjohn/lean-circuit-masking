/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecMerge

/-!
# Correctness and strong noninterference of the balanced A2B

The induction uses the complete circuits of the two children. Neither
child needs an order above its own share count minus one.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace Rec

variable {n k a b r g : ℕ}

/-- The recurrence at an internal node. -/
theorem treeSum_split (f : ℕ → ℕ) (hn : 2 ≤ n) :
    treeSum f n = treeSum f (n / 2) + treeSum f (n - n / 2) + f n := by
  rw [treeSum, dite_eq_left hn]

/-- Empty and singleton blocks contribute no cost. -/
theorem treeSum_leaf (f : ℕ → ℕ) (hn : n < 2) : treeSum f n = 0 := by
  rw [treeSum, dite_eq_right (by omega)]

private def Spec (n k r g : ℕ) (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))) :
    Prop :=
  MaskedCircuit.buildOk 1 n n 1 r body = true ∧
  (MaskedCircuit.build 1 n n 1 r body).size = g ∧ Child (MaskedCircuit.build 1 n n 1 r body)

private theorem leaf (hn : n < 2) (hr : r = 0) (hg : g = 0) :
    Spec n k r g (pure [shareIds n 0]) := by
  subst r g
  let s := BuildState.empty (wordSignature k) (1 * n + 0)
  let body : BuildM (wordSignature k) (1 * n + 0) (List (List WireId)) := pure [shareIds n 0]
  have et : body.run' = ([shareIds n 0], s) := rfl
  have ld : (shareIds n 0).length = n := by simp [shareIds]
  have ok := Word.buildOk_single (o := n) et rfl rfl (valid_shares s 0 (by decide)) ld
  refine ⟨ok, rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build _ _ _ _ _ _, fun x ρ i => ?_, ?_⟩
  · rw [Subsingleton.elim i 0]
    refine (congrArg (List.foldr (· ^^^ ·) 0) (Word.output_list et ld x ρ 0)).trans
      ((total_shares s x ρ 0).trans ?_)
    change xorSum (x 0) = ∑ j, x 0 j
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [xorSum, List.ofFn_succ]
  · rw [show n - 1 = 0 by omega]
    exact isSNI_zero _

private theorem internal {op : Adder k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d)
    (hn : 2 ≤ n) (hab : a + b = n) (hr : r = c.randCount + d.randCount + words k n)
    (hg : g = c.size + d.size + op.nodeGates n) : Spec n k r g (op.node n c d) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, l, et, ht, kt, lt, vt, sim⟩ := Adder.run_merge sound hc hd hab hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) hr (by rw [ur]; exact le_rfl)
  have e : (op.node (N := 1 * n + r) n c d).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  have ok := Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand, ur, Nat.zero_add])
    kt.valid lt
  refine ⟨ok, ?_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build _ _ _ _ _ _, fun x ρ i => ?_, strong_top (by omega) _ e lt hu vu ht sim⟩
  · change (op.node (N := 1 * n + r) n c d).run'.2.size = g
    rw [e, ht.size, hu.size]
    have : s.size = 0 := rfl
    unfold Adder.nodeGates at *
    omega
  · rw [Subsingleton.elim i 0]
    refine (congrArg (List.foldr (· ^^^ ·) 0) (Word.output_list e lt x ρ 0)).trans
      ((vt _).trans ?_)
    exact (congrArg List.sum (map_shares u x ρ 0)).trans List.sum_ofFn

private theorem tree {op : Adder k} (sound : op.Sound) (n : ℕ) :
    Spec n k (recA2BRand n k) (treeSum op.nodeGates n) (op.a2bBody n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨_, left, hc⟩ := ih (n / 2) (by omega)
      obtain ⟨_, right, hd⟩ := ih (n - n / 2) (by omega)
      rw [Adder.a2bBody, dite_eq_left hn]
      refine internal sound hc hd hn (by omega) (treeSum_split _ hn) ?_
      rw [left, right]
      exact treeSum_split _ hn
    · rw [Adder.a2bBody, dite_eq_right hn]
      exact leaf (by omega) (treeSum_leaf _ (by omega)) (treeSum_leaf _ (by omega))

/-- The addition contract suffices at every split for the complete A2B. -/
theorem Adder.a2b_spec {op : Adder k} (sound : op.Sound) (n : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recA2BRand n k) (op.a2bBody n) = true ∧
    (op.a2b n).size = treeSum op.nodeGates n ∧ Child (op.a2b n) := tree sound n

private theorem spec (n k : ℕ) : Spec n k (recA2BRand n k) (recA2BGates n k) (recA2BBody n k) :=
  tree (prefix_sound k) n

end Rec

/-- Each builder check passes, including the count of allocated random words. -/
theorem recA2B_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recA2BRand n k) (recA2BBody n k) = true :=
  (Rec.spec n k).1

/-- Each output position selects a wire. -/
theorem recA2B_wellFormed (n k : ℕ) : (recA2B n k).WellFormed := (Rec.spec n k).2.2.wf

/-- Every share and random coordinate has a port. -/
theorem recA2B_complete (n k : ℕ) : (recA2B n k).Complete := (Rec.spec n k).2.2.complete

/-- The XOR of the outputs equals the arithmetic sum of the inputs on every tape. -/
theorem recA2B_implements (n k : ℕ) :
    Implements ((recA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun x => x) := (Rec.spec n k).2.2.correct

/-- Strong noninterference at the full order for arithmetic to Boolean conversion. -/
theorem recA2B_isSNI (n k : ℕ) :
    IsSNI ((recA2B n k).toGadget (wordInterp k)) (n - 1) := (Rec.spec n k).2.2.secure

/-- Noninterference at the same order. -/
theorem recA2B_isNI (n k : ℕ) :
    IsNI ((recA2B n k).toGadget (wordInterp k)) (n - 1) := (recA2B_isSNI n k).isNI

/-- Probe isolation at every order. -/
theorem recA2B_isPINI (n k t : ℕ) :
    IsPINI ((recA2B n k).toGadget (wordInterp k)) t := (recA2B_isSNI n k).isPINI_each_order t

/-- The conversion protects additive sharings with one more share than probes. -/
theorem recA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((recA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (recA2B_isSNI (n + 1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The output is uniform over the Boolean sharings of the input sum. -/
theorem recA2B_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (recA2B n k).randCount → BitVec k =>
      (⟨((recA2B n k).toGadget (wordInterp k)).output x ρ 0, recA2B_implements n k x ρ 0⟩ :
        (xorEncoding n k).Sharing (∑ i, x 0 i)) :=
  (recA2B_isSNI n k).isUniform_output (recA2B_implements n k)
    (xorEncoding_isCancellative n k) 0 hn (fun s => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨y, hy⟩ := addEncoding_isSurjective m (BitVec k) s
      exact ⟨fun _ => y, hy⟩) x

/-- Gate count summed over all internal nodes. -/
theorem recA2B_size (n k : ℕ) : (recA2B n k).size = recA2BGates n k := (Rec.spec n k).2.1

/-- Number of random words summed over all internal nodes. -/
theorem recA2B_randCount (n k : ℕ) : (recA2B n k).randCount = recA2BRand n k := rfl

end Masking.PINIConv
