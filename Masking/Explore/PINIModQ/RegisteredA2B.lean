/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredTree
public import Masking.Explore.PINIModQ.WordPrivacy

/-!
# Security and correctness of the registered conversion

Canonical sampling uses additive sharings over the residue ring. The
unrestricted experiment samples entire fibres of the word decoder.
The observations in both experiments use the real register boundaries.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline BCZ

/-- Probes extend through the circuit. Arithmetic inputs are uniform canonical tuples. -/
def RobustCanonicalProbing {n k : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]
    (q : ℕ) [NeZero q] (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W)
    (ext : W → Finset W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : Fin 1 → ZMod q,
    SameDist
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).val) p.2)
      (fun p : ((i : Fin 1) → CanonicalSharing n k (s' i)) × R =>
        G.obs (P.biUnion ext) (fun i => (p.1 i).val) p.2)

/-- Robust NI suffices for canonical probing whenever every residue fits. -/
theorem robustCanonical_of_ni {n k q : ℕ} [NeZero q]
    {R W : Type*} [Fintype R] [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W} {ext : W → Finset W}
    (hw : q ≤ 2^k) (h : IsRobustNI G ext n) : RobustCanonicalProbing q G ext n := by
  intro P hp s s' v
  obtain ⟨S,c,sim⟩ := h P hp
  have hs : Simulatable (fun (x : Fin 1 → Fin (n+1) → ZMod q) r =>
      G.obs (P.biUnion ext) (fun i j => residueWord k (x i j)) r) S :=
    fun x y e => sim _ _ fun i j hj => congrArg (residueWord k) (e i j hj)
  let e (u : Fin 1 → ZMod q) :=
    (Equiv.piCongrRight fun i => canonicalEquiv (n+1) hw (u i)).prodCongr (Equiv.refl R)
  rw [← count_comp_equiv (e s), ← count_comp_equiv (e s'),
    ← Fintype.card_congr (e s), ← Fintype.card_congr (e s')]
  exact (hs.joint_sharing (fun i => (c i).trans hp)
    (addEncoding_isPrivate n (ZMod q)) s s').comp Prod.snd v

/-- Every output selects a wire and every source has a port. -/
theorem robustA2BQ_valid (n k q : ℕ) :
    (robustA2BQ n k q).WellFormed ∧ (robustA2BQ n k q).Complete :=
  (RegTree.root n k q).box.stage.valid

/-- For a fitting sign test and canonical arithmetic inputs, every tape gives the remainder. -/
theorem robustA2BQ_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((robustA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  let a := RegTree.root n k q
  have h := a.value (x 0) hq hk (by
    intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact hx j)
  rw [← List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn] at h
  exact (congrArg BitVec.toNat ((congrArg xorSum (a.box.stage.output x ρ i)).trans
    (a.box.correct x ρ i))).trans h

/-- For `0 < q`, `2*q ≤ 2^k` and every share below `q`, the output XOR
equals the residue decoder on each tape. -/
theorem robustA2BQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorEncoding n k).decode
      (((robustA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i) =
      (residueEncoding n k q).decode (x 0) := by
  apply BitVec.eq_of_toNat_eq
  refine (robustA2BQ_toNat n k q hq hk x ρ i hx).trans ?_
  exact ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
    ((Nat.mod_lt _ hq).trans_le (by omega)))).symm

/-- The conversion has robust PINI at each order on all inputs. -/
theorem robustA2BQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustA2BQ n k q).toGadget (regInterp (wordInterp k)))
      (robustA2BQ n k q).glitchExt t := by
  exact (RegTree.root n k q).box.stage.secure t

/-- Every positive modulus fitting in one word gives canonical probing privacy. -/
theorem robustA2BQ_isRobustProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q ((robustA2BQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustA2BQ (n+1) k q).glitchExt n :=
  robustCanonical_of_ni hk (robustA2BQ_isRobustPINI (n+1) k q n).isRobustNI

/-- With at least two shares and a positive fitting modulus, unrestricted word
sampling gives full order probing security exactly under divisibility. -/
theorem robustA2BQ_probing_iff (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsRobustProbingSecure ((robustA2BQ (n+2) k q).toGadget (regInterp (wordInterp k)))
      (robustA2BQ (n+2) k q).glitchExt (residueEncoding (n+2) k q) (n+1) ↔ q ∣ 2^k := by
  rw [← residueEncoding_private_iff n hk]
  exact ⟨fun h => private_of_probing ((robustA2BQ_valid (n+2) k q).2.inputsProbeable _)
    (h.isProbingSecure ((robustA2BQ (n+2) k q).isExtension_glitchExt _)),
    (robustA2BQ_isRobustPINI (n+2) k q (n+1)).isRobustProbingSecure⟩

/-- Exact gate, register, random word and register depth costs of the balanced tree. -/
theorem robustA2BQ_cost (n k q : ℕ) :
    let h := Nat.clog 2 n
    let u := (2^h-n)*(n*RegSum.depth k)
    (robustA2BQ n k q).size = n*(n-1)+(n-1)*RegSum.size n k + u ∧
    (robustA2BQ n k q).regCount = (n-1)*RegSum.registers n k + u ∧
    (robustA2BQ n k q).randCount = (n-1)*RegSum.words n k ∧
    (robustA2BQ n k q).depth regCost = h*RegSum.depth k := by
  dsimp only
  have c := (RegTree.root n k q).box.cost (by decide) (by intro e; simp [e,Tree.count])
  simp only [List.length_finRange,Tree.count,Nat.mul_zero,Nat.zero_add] at c
  refine ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.trans ?_⟩
  split
  · rename_i hn
    simp [hn]
  · rfl

/-- The balanced tree has logarithmic depth in each parameter at width at least two. -/
theorem robustA2BQ_depth_le (n k q : ℕ) (hk : 2 ≤ k) :
    (robustA2BQ n k q).depth regCost ≤ Nat.clog 2 n * (10 * Nat.clog 2 k) := by
  have d := robustAddQ_depth_le 1 k q hk
  rw [(robustAddQ_cost 1 k q).2.2.2,ite_eq_right (by decide)] at d
  rw [(robustA2BQ_cost n k q).2.2.2]
  exact Nat.mul_le_mul_left _ d

end Masking.PINIModQ
