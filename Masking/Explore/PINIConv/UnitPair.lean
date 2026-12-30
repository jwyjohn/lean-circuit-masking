/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitRefresh
public import Masking.Explore.PINIConv.StrongPair

/-!
# Depth of the erased interval circuit and its final refresh

Use the stable interpretation with register outputs at their input height.
The final refresh increases the output peak by exactly n-1. Keep the
earlier maximum too, since the depth counts unused gates.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Cslib.Circuits PINIMixed

variable {n k a b : ℕ}

/-- Height of each wire under unit weights and an input profile. -/
def value (c : Rec.Circuit n k) (x : Fin n → ℕ) :=
  c.wireValue (depthInterpretation (fun _ => 1)) (fun _ => x) (fun _ => 0)

/-- Output profile at zero input depth. -/
def profile (c : Rec.Circuit n k) := fun i => value c (fun _ => 0) (c.out 0 i)

/-- Maximum over the actual output wires. -/
def outPeak (c : Rec.Circuit n k) := Depth.peak (profile c)

private theorem input_zero (c : Rec.Circuit n k) :
    c.inputVec (fun _ _ => (0 : ℕ)) (fun _ => 0) = fun _ => 0 := by
  ext i; unfold MaskedCircuit.inputVec; split <;> rfl

/-- The library depth bounds every wire, including input and absent wires. -/
theorem depth_le (c : Rec.Circuit n k) (u : ℕ) :
    c.depth (fun _ => 1) ≤ u ↔ ∀ w, value c (fun _ => 0) w ≤ u := by
  unfold value
  constructor
  · intro h w
    cases w with
    | none => exact Nat.zero_le _
    | some w =>
      simp only [MaskedCircuit.wireValue,input_zero]
      cases w with
      | input => exact Nat.zero_le _
      | gate j =>
        exact (Finset.le_sup (f := gateDepths c.program (fun _ => 1)) (Finset.mem_univ j)).trans h
  · intro h
    unfold MaskedCircuit.depth weightedDepth
    apply Finset.sup_le
    intro j _
    have v := h (some (.gate j))
    simp only [MaskedCircuit.wireValue,input_zero] at v
    exact v

private theorem peak_le {x : Fin n → ℕ} (h : ∀ i, x i ≤ a) : Depth.peak x ≤ a := by
  unfold Depth.peak
  change List.foldr (· ⊔ ·) (⊥ : ℕ) _ ≤ a
  rw [List.foldr_sup_eq_sup_toFinset]
  apply Finset.sup_le
  intro m hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hm)
  exact h j

/-- No output exceeds the gate depth. -/
theorem outPeak_le (c : Rec.Circuit n k) : outPeak c ≤ c.depth (fun _ => 1) :=
  peak_le fun j => (depth_le c _).mp le_rfl (c.out 0 j)

private theorem profile_le (c : Rec.Circuit n k) (i : Fin n) : profile c i ≤ outPeak c := by
  unfold outPeak Depth.peak
  change _ ≤ List.foldr (· ⊔ ·) (⊥ : ℕ) _
  rw [List.foldr_sup_eq_sup_toFinset]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))

private theorem second (c t : Rec.Circuit n k) (h : c.WellFormed) (w) :
    value (seqCircuit t c h) (fun _ => 0) (seqMap t c h (.inr w)) = value t (profile c) w := by
  have eq : ((c.toGadget (depthInterpretation (fun _ => 1))).output (fun _ _ => 0)
      (fun _ => 0)) = fun _ => profile c := by
    funext i j
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have q := seqMap_wire (c₂ := t) (c₁ := c) (h := h) (depthInterpretation (fun _ => 1))
    (fun _ _ => 0) (fun _ => 0) (.inr w)
  change _ = (t.toGadget _).wire w ((c.toGadget _).output _ (fun _ => 0)) (fun _ => 0) at q
  rw [eq] at q
  exact q

/-- Exact depth for a suffix whose output peak reaches a certified upper bound. -/
theorem after (c t : Rec.Circuit n k) (h : c.WellFormed) (r : ReadsRands t)
    (hb : outPeak c ≤ b) (cert : Cert t (outPeak c) b b) :
    (seqCircuit t c h).depth (fun _ => 1) = max (c.depth (fun _ => 1)) b := by
  obtain ⟨g,l,_⟩ := cert (profile c) rfl
  have left (w) : value (seqCircuit t c h) (fun _ => 0) (seqMap t c h (.inl w)) =
      value c (fun _ => 0) w :=
    seqMap_wire (depthInterpretation (fun _ => 1)) (fun _ _ => 0) (fun _ => 0) (.inl w)
  apply le_antisymm
  · apply (depth_le _ _).mpr
    intro w
    obtain ⟨x,rfl⟩ := seqMap_surjective (c₁ := c) (h := h) r w
    cases x with
    | inl v =>
      rw [left]
      exact ((depth_le c _).mp le_rfl v).trans (le_max_left _ _)
    | inr v =>
      rw [second]
      refine le_trans ?_ (le_max_right _ _)
      cases v with
      | none => exact Nat.zero_le _
      | some v =>
        cases v with
        | gate j => exact g j
        | input j =>
          change t.inputVec (fun _ => profile c) (fun _ => 0) j ≤ b
          unfold MaskedCircuit.inputVec
          split
          · exact (profile_le c _).trans hb
          · exact Nat.zero_le _
  · have q := (depth_le (seqCircuit t c h) _).mp le_rfl
    apply max_le
    · exact (depth_le c _).mpr fun w => (left w).symm.le.trans (q _)
    · exact l.trans (peak_le fun i => (second c t h (t.out 0 i)).symm.le.trans (q _))

/-- Exact cost of the complete refresh after any well-formed program. -/
theorem after_refresh (c : Rec.Circuit n k) (h : c.WellFormed) (hn : 0 < n) :
    (thenRefresh c h).depth (fun _ => 1) =
      max (c.depth (fun _ => 1)) (outPeak c + (n-1)) :=
  after _ _ h (fullRefresh_readsRands n k) (Nat.le_add_right _ _) (refresh k _ hn)

/-- Erasure preserves the maximum of the stable word heights over all original wires. -/
theorem erased (c : RegisterCircuit (regSignature (wordSignature k)) (Fin 1) (Fin 1) n n) :
    (eraseRegisters c).depth (fun _ => 1) =
      Finset.univ.sup (fun w => c.program.trace
        (regInterp (depthInterpretation (fun _ => 1))) (fun _ => 0) w) := by
  apply eq_of_forall_ge_iff
  intro u
  rw [depth_le,Finset.sup_le_iff]
  have eq (w) : value (eraseRegisters c) (fun _ => 0) (some ((Erase.lower c.program).wire w)) =
      c.program.trace (regInterp (depthInterpretation (fun _ => 1))) (fun _ => 0) w := by
    simp only [value,MaskedCircuit.wireValue,input_zero]
    exact Erase.trace _ _ _ _
  constructor
  · intro h w _
    exact (eq w).symm.le.trans (h _)
  · rintro h (_ | w)
    · exact Nat.zero_le _
    obtain ⟨v,rfl⟩ := Erase.onto c.program w
    exact (eq v).le.trans (h v (Finset.mem_univ _))

/-- The exact comparison with the refreshed interval tree. -/
theorem pair_comparison (n k : ℕ) (hn : 0 < n) :
    let p := pairRecA2B n k
    let s := strongPairA2B n k
    s.depth (fun _ => 1) = max (p.depth (fun _ => 1)) (outPeak p+(n-1)) ∧
    (p.depth (fun _ => 1) < s.depth (fun _ => 1) ↔
      p.depth (fun _ => 1) < outPeak p+(n-1)) ∧
    s.depth (fun _ => 1) ≤ p.depth (fun _ => 1)+(n-1) := by
  dsimp only
  rw [strongPairA2B,after_refresh _ _ hn]
  exact ⟨rfl,by simp, max_le (Nat.le_add_right _ _)
    (Nat.add_le_add_right (outPeak_le (pairRecA2B n k)) _)⟩

end Masking.PINIConv.UnitDepth
