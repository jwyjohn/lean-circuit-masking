/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PrefixNode

/-!
# Exact domain of the prefix storage condition for the direct trees

Use the final outputs for the last prefix. The earlier prefixes can
use the input ports and zero when addition agrees with XOR on them.
-/

@[expose] public section

namespace Masking.PINIConv

open BCZ Rec PINILimits

variable {n k : ℕ}

private theorem raw_prefix (small : n ≤ 1 ∨ k ≤ 1) (x : Fin (n+1) → BitVec k)
    (j : Fin (n+1)) (hj : j ≠ Fin.last n) :
    xorSum (fun i => if i.val ≤ j.val then x i else 0) = PrefixTape.total x j := by
  unfold PrefixTape.total
  rcases small with hn|hk
  · have h : j.val ≠ n := fun e => hj (Fin.ext e)
    have eq : (fun i : Fin (n+1) => if i.val ≤ j.val then x i else 0) =
        fun i => if i = j then x j else 0 := by
      funext i
      by_cases hi : i = j
      · simp [hi]
      have ne : i.val ≠ j.val := fun e => hi (Fin.ext e)
      simp [hi,show ¬ i.val ≤ j.val by omega]
    rw [eq, ISW.xorSum_single]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left rfl]
    exact fun i _ hi => ite_eq_right hi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : i = 0 := by omega
  subst i
  exact par_xorSum_eq_par_sum _

/-- Each complete PINI conversion supplies all prefixes at these parameters. -/
theorem storesPrefixes_of_small {c : Circuit (n+1) k} (ports : c.Complete)
    (correct : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s)
    (secure : IsPINI (c.toGadget (wordInterp k)) n) (small : n ≤ 1 ∨ k ≤ 1) :
    PrefixTape.StoresPrefixes (c.toGadget (wordInterp k)) := by
  choose a ha using fun i : Fin (n+1) => ports (.inl (0,i))
  let w := fun i j : Fin (n+1) => if j = Fin.last n then c.out 0 i
    else if i.val ≤ j.val then some (.input (a i)) else none
  have raw (x : Fin (n+1) → BitVec k) (r i j) (hj : j ≠ Fin.last n) :
      (c.toGadget (wordInterp k)).wire (w i j) (fun _ => x) r =
        if i.val ≤ j.val then x i else 0 := by
    dsimp only [w]
    rw [ite_eq_right hj]
    split
    · exact c.toGadget_wire_input_share _ _ _ _ _ (ha i)
    rfl
  refine ⟨w, fun i => ite_eq_left rfl, ?_, ?_⟩
  · intro i x y agree r
    let A := Finset.univ.erase i
    have hA : A.card ≤ n := by simp [A]
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI secure A hA (fun _ => x) (fun _ => y)
      (fun _ l hl => agree l (Finset.mem_erase.mp hl).1)).exists_equiv
    refine ⟨e r, fun l hl => funext fun j => ?_⟩
    by_cases hj : j = Fin.last n
    · dsimp only [w]
      rw [ite_eq_left hj]
      exact congrFun (he r) (0,⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ l⟩⟩)
    simp only [raw _ _ _ _ hj,agree _ hl]
  intro x r j
  by_cases hj : j = Fin.last n
  · subst j
    simp only [w,ite_true,PrefixTape.total,Fin.val_last,ite_eq_left (Nat.le_of_lt_succ (Fin.isLt _))]
    exact correct (fun _ => x) r 0
  simp only [raw _ _ _ _ hj]
  exact raw_prefix small x j hj

/-- A nontrivial crossing prefix is the only obstruction in these two trees. -/
theorem Direct.Core.storesPrefixes_iff {op : Direct.Core k} (sound : op.Sound)
    (kind : op = Direct.dense k ∨ op = Direct.sparse k) (n : ℕ) :
    PrefixTape.StoresPrefixes ((op.circuit (n+1)).toGadget (wordInterp k)) ↔ n ≤ 1 ∨ k ≤ 1 := by
  constructor
  · intro h
    by_contra! he
    rw [Direct.Core.circuit,Direct.Core.body,dite_eq_left (show 2 ≤ n+1 by omega)] at h
    exact Grid.node sound kind (Direct.Core.spec sound ((n+1)/2)).2.2
      (Direct.Core.spec sound (n+1-(n+1)/2)).2.2 (Grid.zero sound (by omega))
      (by omega) (by omega) (by omega) (by omega) (treeSum_split _ (by omega)) h
  have spec := (Direct.Core.spec sound (n+1)).2.2
  exact storesPrefixes_of_small (c := op.circuit (n+1))
    (MaskedCircuit.complete_build _ _ _ _ _ _) spec.correct spec.secure

/-- Exact prefix storage domain of the dense direct tree. -/
theorem piniRecA2B_storesPrefixes_iff (n k : ℕ) :
    PrefixTape.StoresPrefixes ((piniRecA2B (n+1) k).toGadget (wordInterp k)) ↔ n ≤ 1 ∨ k ≤ 1 :=
  Direct.Core.storesPrefixes_iff (Direct.dense_sound k) (.inl rfl) n

/-- Exact prefix storage domain of the sparse direct tree. -/
theorem sparseRecA2B_storesPrefixes_iff (n k : ℕ) :
    PrefixTape.StoresPrefixes ((sparseRecA2B (n+1) k).toGadget (wordInterp k)) ↔ n ≤ 1 ∨ k ≤ 1 :=
  Direct.Core.storesPrefixes_iff (Direct.sparse_sound k) (.inr rfl) n

end Masking.PINIConv
