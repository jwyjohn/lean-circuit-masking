/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Fold
public import Masking.Explore.PINIModQ.Unary

/-!
# Conversion from arithmetic residues to Boolean shares

The zero gate also covers the empty input case. For `0 < q`,
`2 * q ≤ 2 ^ k` and input words below `q`, each step of the nonempty
fold computes the canonical representative. The fold uses a positive
share count. The empty input returns an empty list without calling the fold.
Simulation applies to all word inputs and every modulus.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV

private theorem conversion_cert (n k q : ℕ) :
    Certified (a2bQBody n k q) (foldGates n k (n - 1))
      (fun x y => Represents q (List.ofFn x) y) := by
  let s := BuildState.empty (wordSignature k) (1 * n + foldRand n k (n - 1))
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  cases n with
  | zero =>
    refine ⟨u, u, [], 0, hu, vu, bind_run eu,
      (Step.refl u).cast (by simp [foldGates]) (by simp [foldRand]) rfl,
      by simp [Valid], rfl, fun _ _ => ?_, fun _ _ _ hc => by omega⟩
    simp [Represents, total]
  | succ n =>
    have hx := known_shares u 0 (by decide)
    have hr : randId 1 (n + 1) 0 + u.nextRand + foldRand (n + 1) k n ≤
        1 * (n + 1) + foldRand (n + 1) k n := by rw [ur]; exact le_rfl
    obtain ⟨a, rest, hs⟩ : ∃ a rest, shareIds (n + 1) 0 = a :: rest := by
      simp [shareIds, List.range_succ_eq_map]
    have hl : rest.length = n := by simpa [shareIds] using (congrArg List.length hs).symm
    have e : (a2bQBody (n + 1) k q).run' = (do
        let ys ← convertM (randId 1 (n + 1) 0) (1 * (n + 1) + foldRand (n + 1) k n) q
          (shareIds (n + 1) 0)
        pure [ys]) u := bind_run eu
    rw [hs] at hx e
    obtain ⟨ys, t, d, et, ht, ky, ly, vt, sim⟩ :=
      fold_transfer (n := n) q u a rest hu.last vu hx (by rw [hl]; exact hr)
    rw [hl] at ht sim
    simp only [convertM, hl] at e
    refine ⟨u, t, ys, d, hu, vu, e.trans (bind_run et), ht, ky.valid, ly, fun x ρ => ?_, ?_⟩
    · have value := vt (inputs x ρ)
      rw [← hs] at value
      dsimp only
      rw [← map_shares u x ρ 0]
      exact value
    · rw [hs]
      exact sim

/-- Every gate has valid inputs and all allocation and output checks pass. -/
theorem a2bQ_buildOk (n k q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (foldRand n k (n - 1)) (a2bQBody n k q) = true :=
  (conversion_cert n k q).buildOk

/-- Every output position selects a program wire. -/
theorem a2bQ_wellFormed (n k q : ℕ) : (a2bQ n k q).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (a2bQ_buildOk n k q)

/-- Each input share and random word has a port. -/
theorem a2bQ_complete (n k q : ℕ) : (a2bQ n k q).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, return the canonical sum of shares below `q` on every tape. -/
theorem a2bQ_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  have h := (conversion_cert n k q).value x ρ i hq hk (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hx j)
  rw [List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- For `0 < q`, `2 * q ≤ 2 ^ k` and input shares below `q`, both decoders agree. -/
theorem a2bQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (a2bQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorEncoding n k).decode (((a2bQ n k q).toGadget (wordInterp k)).output x ρ i) =
      (residueEncoding n k q).decode (x 0) := by
  apply BitVec.eq_of_toNat_eq
  refine (a2bQ_toNat n k q hq hk x ρ i hx).trans ?_
  simp only [residueEncoding, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ hq).trans_le (by omega))).symm

/-- The conversion satisfies SNI on arbitrary word inputs. -/
theorem a2bQ_isSNI (n k q : ℕ) :
    IsSNI ((a2bQ n k q).toGadget (wordInterp k)) (n - 1) :=
  (conversion_cert n k q).isSNI

/-- The conversion satisfies PINI at every order on arbitrary word inputs. -/
theorem a2bQ_isPINI (n k q t : ℕ) :
    IsPINI ((a2bQ n k q).toGadget (wordInterp k)) t :=
  (a2bQ_isSNI n k q).isPINI_each_order t

/-- The circuit uses the fold and one shared zero gate. -/
theorem a2bQ_cost (n k q : ℕ) :
    (a2bQ n k q).size = foldGates n k (n - 1) + 1 ∧
    (a2bQ n k q).randCount = foldRand n k (n - 1) :=
  ⟨(conversion_cert n k q).size, rfl⟩

end Masking.PINIModQ
