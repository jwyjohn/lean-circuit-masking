/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Composition.Instances
import Masking.Explore.PINIConv.KSProgram
import Masking.Explore.PINIConv.Seq
import Masking.Gadgets.CGV14.Ripple
import Masking.LowerBounds.Refresh.ThreeShares
import Masking.Security.Folklore.XorSum
import Masking.Tools.FastCheck.Decide

/-!
# Refresh in the propagate update

Fix the second operand of the ISW gadget to the constant sharing used by the adder.
Then check the isolated propagate update with an arbitrary SNI refresh circuit.
The network keeps the input, the shifted words and every wire of both circuits.
-/

namespace MaskingTest.Review.P2b

open Masking Masking.PINIConv Cslib.Circuits

private def ones (n k : ℕ) (i : Fin n) : BitVec k :=
  if i.val = 0 then BitVec.allOnes k else 0

/-- ISW multiplication with the second operand fixed to the constant sharing. -/
def fixedISW (n k : ℕ) : Gadget (Fin 1) (Fin 1) n n (BitVec k)
    (Fin (iswMul n k).randCount → BitVec k)
    (Option (Wire (iswMul n k).inputCount (iswMul n k).size)) where
  wire w x := ((iswMul n k).toGadget (wordInterp k)).wire w ![x 0, ones n k]
  out := (iswMul n k).out

/-- The constant operand costs no input shares in the SNI simulation. -/
theorem fixedISW_isSNI (n k : ℕ) : IsSNI (fixedISW n k) (n - 1) := by
  intro P O h
  obtain ⟨S, hS, hs⟩ := iswMul_isSNI n k P O h
  refine ⟨fun _ => S 0, fun _ => hS 0, fun x y hxy => ?_⟩
  refine hs ![x 0, ones n k] ![y 0, ones n k] ?_
  intro i j hj
  match i with
  | 0 => exact hxy 0 j hj
  | 1 => rfl

/-- The output preserves the secret and is uniform over its Boolean sharings. -/
theorem fixedISW_refresh (n k : ℕ) :
    Implements (fixedISW n k) (xorEncoding n k) (xorEncoding n k) (fun s => s) ∧
    ∀ x, HasUniformOutput (fixedISW n k) x 0 (xorEncoding n k) (xorSum (x 0)) := by
  suffices h : Implements (fixedISW n k) (xorEncoding n k) (xorEncoding n k) (fun s => s) from
    ⟨h, (fixedISW_isSNI n k).hasUniformOutput_xorRefresh h⟩
  intro x r i
  rw [Subsingleton.elim i 0]
  refine (iswMul_implements n k ![x 0, ones n k] r 0).trans ?_
  change xorSum (x 0) &&& xorSum (ones n k) = xorSum (x 0)
  cases n with
  | zero => simp [xorSum_zero]
  | succ m =>
    rw [xorSum_succ (ones (m + 1) k)]
    have tail : (fun j : Fin m => ones (m + 1) k j.succ) = fun _ => 0 := by
      funext j
      simp [ones]
    rw [tail, xorSum_const_zero]
    simp [ones]

private def shiftShares (n k d : ℕ) : Gadget (Fin 1) (Fin 1) n n (BitVec k) Unit (Fin n) where
  wire j x _ := x 0 j <<< d
  out _ j := j

variable {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (d : ℕ)

private abbrev shiftedCell : Cell (BitVec k) n :=
  ⟨Fin 1, Fin 1, Unit × (Fin c.randCount → BitVec k),
    Fin n ⊕ Option (Wire c.inputCount c.size), (c.toGadget (wordInterp k)).comp (shiftShares n k d)⟩

/-- Apply the ISW product to an input and a refresh of its left shift. -/
def propagate : Network (BitVec k) n (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
  (Network.nil.snoc (shiftedCell c d) id).snoc (wordCell (iswMul n k))
    fun a => if a = 0 then .inl 0 else .inr 0

/-- Any correct refresh suffices for the decoded update. -/
theorem propagate_implements
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s => s)) :
    Implements ((propagate c d).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => s 0 &&& (s 0 <<< d)) := by
  have hs : Implements (shiftShares n k d) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 <<< d) := fun x _ _ => CGV.xorSum_linear (isXorLinear_shiftLeft d) (x 0)
  exact (propagate c d).implements_select (xorEncoding n k)
    (((), fun (s : Fin 1 → BitVec k) _ => s 0 <<< d), fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1)
    ⟨⟨trivial, implements_comp hc hs⟩, iswMul_implements n k⟩ _

/-- The isolated update has SNI at order n minus one with any SNI refresh of that order. -/
theorem propagate_isSNI (hc : IsSNI (c.toGadget (wordInterp k)) (n - 1)) :
    IsSNI ((propagate c d).select fun _ : Fin 1 => .inr 0) (n - 1) := by
  have hs : IsNI (shiftShares n k d) (n - 1) :=
    (isPINI_of_index_local (shiftShares n k d) id
      (fun _ _ _ h _ => congrArg (fun a : BitVec k => a <<< d) (h 0))
      (fun _ _ => rfl) (n - 1)).isNI
  have hr : (shiftedCell c d).IsRefresh (n - 1) :=
    ⟨inferInstanceAs (Subsingleton (Fin 1)), hc.comp_isNI hs⟩
  have cells : (propagate c d).cells = [shiftedCell c d, wordCell (iswMul n k)] := rfl
  refine (propagate c d).isSNI ?_ ?_ ?_ _ fun _ => ⟨_, rfl, iswMul_isSNI n k⟩
  · intro C h
    rw [cells, List.mem_pair] at h
    rcases h with rfl | rfl
    · exact (hc.comp_isNI hs).isNI
    · exact (iswMul_isSNI n k).isNI
  · intro C h
    rw [cells, List.mem_pair] at h
    rcases h with rfl | rfl <;> exact inferInstanceAs (Subsingleton (Fin 1))
  · rintro ((⟨⟨⟩⟩ | a) | a) ((⟨⟨⟩⟩ | b) | b) he h₁ h₂
    · exact (h₁ hr).elim
    · exact (h₁ hr).elim
    · exact (h₂ hr).elim
    · exact congrArg Sum.inr ((show Function.Injective
        (fun i : Fin 2 => if i = 0 then (.inl 0 : Fin 1 ⊕ Fin 1) else .inr 0) by
          unfold Function.Injective
          decide) (Sum.inl_injective he))

example (n k d : ℕ) : IsSNI ((propagate (fullRefresh n k) d).select fun _ : Fin 1 => .inr 0)
    (n - 1) := propagate_isSNI _ d (fullRefresh_isSNI n k)

example (k d : ℕ) : IsSNI ((propagate (refreshThree k) d).select fun _ : Fin 1 => .inr 0) 2 :=
  propagate_isSNI _ d (refreshThree_isSNI k)

example (n k d : ℕ) :
    Implements ((propagate (fullRefresh n k) d).select fun _ : Fin 1 => .inr 0)
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 &&& (s 0 <<< d)) :=
  propagate_implements _ d (fullRefresh_implements n k)

example (k d : ℕ) :
    Implements ((propagate (refreshThree k) d).select fun _ : Fin 1 => .inr 0)
      (xorEncoding 3 k) (xorEncoding 3 k) (fun s _ => s 0 &&& (s 0 <<< d)) :=
  propagate_implements _ d (refreshThree_implements k)

/-! The guards below evaluate one implementation of the isolated update. -/

private def viaFull (n k d : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (2 * (n * (n - 1) / 2)) do
    let ps := shareIds n 0
    let qs ← shlSharesByM d ps
    let rs ← fullRefreshM (randId 1 n 0) qs
    let ys ← iswMulM (randId 1 n 0) ps rs
    pure [ys]

#guard (viaFull 2 4 1).size == 12 && fastIsSNI (viaFull 2 4 1) 1
#guard decide (Implements ((viaFull 2 4 1).toGadget (wordInterp 4)) (xorEncoding 2 4)
  (xorEncoding 2 4) (fun s _ => s 0 &&& (s 0 <<< 1)))

end MaskingTest.Review.P2b
