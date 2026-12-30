/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredDecode
import Masking.Explore.PINIModQ.Decode
import Masking.Explore.PINIModQ.TreeValue

namespace MaskingTest.Review.P5d
open Masking Masking.BCZ Masking.PINIConv Masking.PINIModQ

example : [0].map (decodeBit 1) = [0] ∧ [0,1].map (decodeBit 2) = [0,1] ∧
    [0,1,2].map (decodeBit 3) = [0,1,1] ∧ [1,3].map (decodeBit 4) = [1,0] := by decide

variable {n k q : ℕ}

/-- Exact range of the interval test on all canonical words at positive width. -/
theorem interval_domain (hk : 0 < k) (hq : q ≤ 2^k) :
    (∀ a : BitVec k, a.toNat < q → (intervalWord q a).toNat = decodeBit q a.toNat) ↔
      3*q ≤ 2*2^k := by
  have half : 2*2^(k-1) = 2^k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have pos := Nat.two_pow_pos (k-1)
  have l : lo q ≤ 2^(k-1) := by unfold lo; omega
  have lin : IsXorLinear (high (k := k)) := isXorLinear_ushiftRight _
  constructor
  · intro h
    by_contra! bad
    let a := BitVec.ofNat k (2^(k-1))
    have av : a.toNat = 2^(k-1) := (BitVec.toNat_ofNat ..).trans
      (Nat.mod_eq_of_lt (by omega))
    have u : 2^(k-1) < hi q := by unfold hi; omega
    have p : 0 < lo q := by unfold lo; omega
    have low := (high_bias_iff hk l a).mpr (by omega)
    have top := (high_bias_iff hk (le_refl (2^(k-1))) a).mpr (by omega)
    have e : bias k (hi q) = bias k (2^(k-1)) := by
      simp [bias,Nat.sub_eq_zero_of_le u.le]
    have fail := h a (by omega)
    rw [intervalWord,lin,BitVec.toNat_xor,e,low,top,decodeBit_eq (by omega),av,
      ite_eq_left l,ite_eq_left (le_refl _),ite_eq_left ⟨l,u⟩] at fail
    contradiction
  intro fit a ha
  have u : hi q ≤ 2^(k-1) := by unfold hi; omega
  have low := (high_bias_iff hk l a).mpr (by unfold lo; omega)
  have top := (high_bias_iff hk u a).mpr (by unfold hi; omega)
  rw [intervalWord,lin,BitVec.toNat_xor,low,top,decodeBit_eq ha]
  have : lo q ≤ hi q := by unfold lo hi; omega
  split_ifs <;> first | omega | rfl

private theorem window_value (hn : 0 < n) (x : Fin 1 → Words n k)
    (r : Words (intervalQ n k q).randCount k) (i : Fin 1) :
    xorSum (((intervalQ n k q).toGadget (wordInterp k)).output x r i) =
      intervalWord q (xorSum (x 0)) :=
  (intervalQ_cert n k q).value x r i hn

private theorem ordinary_value (hn : 0 < n) (x : Fin 1 → Words n k)
    (r : Words (decodeQ n k q).randCount k) (i : Fin 1) :
    xorSum (((decodeQ n k q).toGadget (wordInterp k)).output x r i) =
      intervalWord q (treeValue q (List.ofFn (x 0))) := by
  revert r
  rw [decodeQ,ite_eq_right hn.ne']
  intro r
  rw [seq_output,Gadget.output_comp,window_value hn,recA2BQ_raw]

private theorem indexed {g r w d : ℕ} {f : (Fin 1 → Words n k) → Fin 1 → BitVec k}
    (b : PINIMixed.Pipeline.Box n k 1 1 f g r w d) (x : Fin 1 → Words n k)
    (s : Words b.stage.indexedCircuit.randCount k) (i : Fin 1) :
    xorSum ((b.stage.indexedCircuit.toGadget (regInterp (wordInterp k))).output x s i) =
      f x i := by
  revert s
  rw [PINIMixed.Pipeline.Stage.indexedCircuit_eq]
  intro s
  erw [b.stage.output x s i,b.correct]

/-- The two decoders compute one word function even outside their stated domain. -/
theorem decoder_values (hn : 0 < n) (x : Fin 1 → Words n k)
    (r : Words (decodeQ n k q).randCount k) (s : Words (robustDecodeQ n k q).randCount k)
    (i : Fin 1) :
    let v := intervalWord q (treeValue q (List.ofFn (x 0)))
    xorSum (((decodeQ n k q).toGadget (wordInterp k)).output x r i) = v ∧
    xorSum (((robustDecodeQ n k q).toGadget (regInterp (wordInterp k))).output x s i) = v :=
  ⟨ordinary_value (q := q) hn x r i,
   (indexed (RegBit.decoder n k q) x s i).trans (ite_eq_right hn.ne')⟩

/-- The width condition matters even on the all-zero tuple. -/
example (r : Words (decodeQ 2 3 5).randCount 3) (s : Words (robustDecodeQ 2 3 5).randCount 3) :
    let x : Fin 1 → Words 2 3 := fun _ _ => 0
    ResidueShares 5 (x 0) ∧ decodeBit 5 0 = 0 ∧
    xorSum (((decodeQ 2 3 5).toGadget (wordInterp 3)).output x r 0) = 1 ∧
    xorSum (((robustDecodeQ 2 3 5).toGadget (regInterp (wordInterp 3))).output x s 0) = 1 := by
  intro x
  obtain ⟨a,b⟩ := decoder_values (q := 5) (by decide) x r s 0
  have h : intervalWord 5 (treeValue 5 (List.ofFn (x 0))) = 1 := by
    change intervalWord 5 (treeValue 5 [0#3,0]) = 1
    rw [treeValue,dite_eq_left (by decide)]
    change intervalWord 5 (conditionalSub 5 (treeValue 5 [0#3] + treeValue 5 [0#3])) = 1
    rw [treeValue,dite_eq_right (by decide)]
    decide
  exact ⟨fun _ => by decide, by decide, a.trans h, b.trans h⟩

/-- Without the input range even a singleton can give a different bit. -/
example (r : Words (decodeQ 1 3 3).randCount 3) (s : Words (robustDecodeQ 1 3 3).randCount 3) :
    let x : Fin 1 → Words 1 3 := fun _ _ => 4
    decodeBit 3 (4%3) = 1 ∧
    xorSum (((decodeQ 1 3 3).toGadget (wordInterp 3)).output x r 0) = 0 ∧
    xorSum (((robustDecodeQ 1 3 3).toGadget (regInterp (wordInterp 3))).output x s 0) = 0 := by
  intro x
  obtain ⟨a,b⟩ := decoder_values (q := 3) (by decide) x r s 0
  have h : intervalWord 3 (treeValue 3 (List.ofFn (x 0))) = 0 := by
    change intervalWord 3 (treeValue 3 [4#3]) = 0
    rw [treeValue,dite_eq_right (by decide)]
    decide
  exact ⟨by decide,a.trans h,b.trans h⟩

end MaskingTest.Review.P5d
