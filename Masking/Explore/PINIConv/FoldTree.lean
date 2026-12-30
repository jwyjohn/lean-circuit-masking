/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitPair

/-!
# A balanced XOR of a nonempty list of mask wires
-/

@[expose] public section

namespace Masking.PINIConv.FoldTree

open Word BCZ Coron CGV
open UnitDepth (Back Check)

variable {k N n d : ℕ}

/-- Split the mask list at the midpoint and emit a binary XOR at the join. -/
def tree (n : ℕ) (xs : List WireId) : BuildM (wordSignature k) N WireId :=
  if _ : 2 ≤ n then do
    let a ← tree (n/2) (xs.take (n/2))
    let b ← tree (n-n/2) (xs.drop (n/2))
    Word.xor a b
  else getWire xs 0
termination_by n
decreasing_by all_goals omega

/-- Restrict through a balanced XOR tree. -/
instance (n : ℕ) (xs : List WireId) : Back (tree (k := k) (N := N) n xs) := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    rw [tree]
    split
    · have a := ih (n/2) (by omega) (xs.take (n/2))
      have b := ih (n-n/2) (by omega) (xs.drop (n/2))
      infer_instance
    infer_instance

/-- The gate count is one less than the length. Only the given wires affect the gates. -/
theorem run (n : ℕ) (hn : 0 < n) (s : Word.State k N) (xs : List WireId)
    (len : xs.length = n) (valid : Valid s xs) :
    ∃ w t, tree n xs s = (w,t) ∧ Step s t (n-1) 0 0 ∧ w < N + t.size ∧
      (∀ x, valAt t x w = total s xs x) ∧
      ∀ j, N+s.size ≤ j → j < N+t.size → ∀ x y,
        (∀ u ∈ xs, valAt s x u = valAt s y u) → valAt t x j = valAt t y j := by
  induction n using Nat.strong_induction_on generalizing s xs with
  | ind n ih =>
    rw [tree]
    split
    · have vl : Valid s (xs.take (n/2)) := fun _ h => valid _ (List.mem_of_mem_take h)
      have vr : Valid s (xs.drop (n/2)) := fun _ h => valid _ (List.mem_of_mem_drop h)
      obtain ⟨a,u,eu,hu,ha,va,wa⟩ :=
        ih (n/2) (by omega) (by omega) s _ (by simp [len,Nat.div_le_self]) vl
      obtain ⟨b,v,ev,hv,hb,vb,wb⟩ :=
        ih (n-n/2) (by omega) (by omega) u _ (by simp [len]) (hu.keep vr)
      obtain ⟨t,et,ht,vt⟩ := run_xor v (hv.valid ha) hb
      have vo (x) : valAt t x (N+v.size) = total s xs x := by
        rw [vt,hv.old _ _ ha,va,vb,total_keep hu vr,← total_append,List.take_append_drop]
      refine ⟨_,_,(bind_run eu).trans ((bind_run ev).trans et),
        ((hu.trans hv).trans ht).cast (by omega) rfl rfl,ht.last,vo,?_⟩
      intro j lo up x y h
      by_cases e : j < N+v.size
      · rw [ht.old _ _ e,ht.old _ _ e]
        by_cases l : j < N+u.size
        · rw [hv.old _ _ l,hv.old _ _ l]
          exact wa _ lo l x y (fun _ hi => h _ (List.mem_of_mem_take hi))
        refine wb j (by omega) e x y fun i hi => ?_
        rw [hu.old _ _ (vr i hi),hu.old _ _ (vr i hi),h i (List.mem_of_mem_drop hi)]
      rw [ht.size] at up
      rw [show j = N+v.size by omega,vo,vo,total,total,List.map_congr_left h]
    · have eq : n = 1 := by omega
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (len.trans eq)
      rw [eq]
      exact ⟨x,s,by simp [getWire],Step.refl _,valid _ (by simp),
        fun _ => by simp [total],fun _ lo up => (not_lt_of_ge lo up).elim⟩

/-- With all masks at depth zero the output depth is the ceiling logarithm. -/
theorem depth (e : Depth.Env k N) (n : ℕ) (hn : 0 < n) (xs : List WireId)
    (len : xs.length = n) (hv : ∀ i ∈ xs, e.v i = 0) (hd : Nat.clog 2 n ≤ d) :
    Check e d (tree n xs) (fun w => e.v w = Nat.clog 2 n) := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    rw [tree]
    split
    · rename_i h
      have eq := Depth.midpoint 1 h
      simp only [Nat.mul_one] at eq
      refine (ih (n/2) (by omega) (by omega) _ (by simp [len,Nat.div_le_self])
        (fun _ hi => hv _ (List.mem_of_mem_take hi)) (by omega)).bind fun a ha => ?_
      refine (ih (n-n/2) (by omega) (by omega) _ (by simp [len])
        (fun _ hi => hv _ (List.mem_of_mem_drop hi)) (by omega)).bind fun b hb => ?_
      exact (UnitDepth.xor e a b (d := d) (by omega)).post fun _ hw => by omega
    · have h : 0 < xs.length := by omega
      exact (UnitDepth.get e xs 0 h).post fun w hw => by
        rw [hw,hv _ (List.getElem_mem h),Nat.clog_of_right_le_one (by omega)]

end Masking.PINIConv.FoldTree
