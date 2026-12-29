/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.B2AProgram
import Masking.Security.MixedPINI.Decoded

/-!
# The intermediate XOR of four shares

The first gate of the bare fold reads two of the four shares. The total
and any one input share do not determine this gate.
-/

namespace Masking.PINIConv

private def bare (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 1 :=
  MaskedCircuit.build 1 4 1 1 0 do
    let a ← recombineM 4 0 (shareIds 4 0)
    pure [[a]]

private def firstXor (k : ℕ) :=
  ((bare k).toGadget (wordInterp k)).wire (some (.gate ⟨0, by change 0 < 3; decide⟩))

example (k : ℕ) (hk : 0 < k) (i : Fin 4) :
    ¬ SimulatableDec (firstXor k) (xorEncoding 4 k) (fun _ => {i}) := by
  let x : Fin 1 → Fin 4 → BitVec k := fun _ _ => 0
  let y : Fin 1 → Fin 4 → BitVec k := fun _ =>
    if i = 0 ∨ i = 2 then ![0, 1, 0, 1] else ![1, 0, 1, 0]
  have agree : AgreeOn (fun _ => {i}) x y := by
    intro a j hj
    obtain rfl := Finset.mem_singleton.mp hj
    fin_cases j <;> simp [x, y]
  have same (a : Fin 1) : xorSum (x a) = xorSum (y a) := by
    unfold y
    split <;> simp [xorSum, List.ofFn_succ, x]
  intro h
  obtain ⟨d, hd⟩ := (h x y agree same).exists_equiv
  have e := hd (fun _ => 0)
  have v (z : Fin 1 → Fin 4 → BitVec k) (ρ) : firstXor k z ρ = z 0 0 ^^^ z 0 1 := by
    let s := BuildState.empty (wordSignature k) (1 * 4 + 0)
    let b : BuildM (wordSignature k) (1 * 4 + 0) (List (List WireId)) := do
      let a ← recombineM 4 0 (shareIds 4 0)
      pure [[a]]
    refine (Word.wire_val (o := 1) b z ρ 4).trans ?_
    obtain ⟨u, eu, hu, vu⟩ := Word.run_xor s (a := 0) (b := 1)
      (by change 0 < 4; decide) (by change 1 < 4; decide)
    obtain ⟨w, ew, hw, _⟩ := Word.run_xor u hu.last (b := 2) (hu.valid (by change 2 < 4; decide))
    obtain ⟨t, et, ht, _⟩ := Word.run_xor w hw.last (b := 3)
      ((hu.trans hw).valid (by change 3 < 4; decide))
    have run : b.run'.2 = t := by
      change ((do
        let r ← Word.xor 0 1
        let a ← Word.xor r 2
        Word.xor a 3 : BuildM (wordSignature k) 4 _) s).2 = t
      simp only [BuildM.bind_apply, eu, ew, et]
    rw [run]
    refine ((hw.trans ht).old _ _ hu.last).trans ((vu _).trans ?_)
    exact congrArg₂ (· ^^^ ·) (Word.valAt_share s z ρ 0 0) (Word.valAt_share s z ρ 0 1)
  rw [v, v] at e
  unfold y at e
  split at e <;> simp [x] at e <;> omega

#guard (List.range 12).all fun n => [0, 1, 2, 3, 4, 6, 10, 32, 64].all fun k =>
  let r := ksRounds k
  let p := n * (n - 1) / 2
  let extra := ksB2ALayers n * (n - 1)
  ksB2AGates n k == ksCgvGates n k + 2 * extra &&
  ksB2ARand n k == (n - 1) * (n + (3 * r - 1) * p) + extra &&
  decide (ksB2AGates n k ≤ 13 * n ^ 3 * (Nat.clog 2 k + 1)) &&
  decide (ksB2ARand n k ≤ 5 * n ^ 3 * (Nat.clog 2 k + 1))

end Masking.PINIConv
