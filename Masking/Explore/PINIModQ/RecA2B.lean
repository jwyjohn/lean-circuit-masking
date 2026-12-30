/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TreeMerge
public import Masking.Explore.PINIModQ.WordPrivacy

/-!
# Arithmetic to Boolean conversion by a balanced tree

For `0 < q`, `2 * q ≤ 2 ^ k` and inputs below `q`, each subtree returns
a Boolean sharing of a canonical residue. Its SNI order depends only on
the number of leaves. This includes empty inputs.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv

private def TreeSpec (n k q r g : ℕ)
    (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))) : Prop :=
  MaskedCircuit.buildOk 1 n n 1 r body = true ∧
  (MaskedCircuit.build 1 n n 1 r body).size = g ∧
  Block (Represents q) (MaskedCircuit.build 1 n n 1 r body)

private theorem treeLeaf {n k q r g : ℕ} (hn : n < 2) (hr : r = 0) (hg : g = 0) :
    TreeSpec n k q r g (pure [shareIds n 0]) := by
  subst r g
  let s := BuildState.empty (wordSignature k) (1 * n + 0)
  let body : BuildM (wordSignature k) (1 * n + 0) (List (List WireId)) := pure [shareIds n 0]
  have run : body.run' = ([shareIds n 0], s) := rfl
  have len : (shareIds n 0).length = n := by simp [shareIds]
  have ok := buildOk_single (o := n) run rfl rfl (valid_shares s 0 (by decide)) len
  refine ⟨ok, rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build _ _ _ _ _ _, fun x ρ i => ?_, ?_⟩
  · have val := (congrArg (List.foldr (· ^^^ ·) 0) (output_list run len x ρ i)).trans
      (total_shares s x ρ 0)
    change Represents q (List.ofFn (x 0)) (xorSum (((MaskedCircuit.build 1 n n 1 0 body).toGadget
      (wordInterp k)).output x ρ i))
    unfold xorSum
    rw [val]
    intro _ _ hx
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp [xorSum]
    · have lt := hx (x 0 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
      simp [xorSum, List.ofFn_succ, Nat.mod_eq_of_lt lt]
  · rw [show n - 1 = 0 by omega]
    exact isSNI_zero _

private theorem ofCert {n k q r g : ℕ}
    {body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
    (h : Certified body g (fun x => Represents q (List.ofFn x))) :
    TreeSpec n k q r (g + 1) body :=
  ⟨h.buildOk, h.size, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ h.buildOk,
    MaskedCircuit.complete_build _ _ _ _ _ _, h.value, h.isSNI⟩

private theorem treeNode {n a b k q r g : ℕ} {c : Rec.Circuit a k} {d : Rec.Circuit b k}
    (hc : Block (Represents q) c) (hd : Block (Represents q) d)
    (hn : 0 < n) (hab : a + b = n) (hr : r = c.randCount + d.randCount + treeWords k n)
    (hg : g = c.size + d.size + (treeAdder k q).nodeGates n) :
    TreeSpec n k q r g ((treeAdder k q).node n c d) := by
  have pos : 1 ≤ c.size + d.size + (treeAdder k q).nodeGates n :=
    (Nat.le_add_left 1 _).trans (Nat.le_add_left _ _)
  rw [hg, ← Nat.sub_add_cancel pos]
  exact ofCert (hc.node hd hn hab hr)

private theorem treeSpec (n k q : ℕ) :
    TreeSpec n k q (recA2BQRand n k) (recA2BQGates n k) (recA2BQBody n k q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨_, left, hc⟩ := ih (n / 2) (by omega)
      obtain ⟨_, right, hd⟩ := ih (n - n / 2) (by omega)
      rw [recA2BQBody, dite_eq_left hn]
      refine treeNode hc hd (by omega) (by omega) (Rec.treeSum_split (treeWords k) hn) ?_
      rw [left, right]
      simp only [recA2BQGates, Rec.treeSum_split _ hn, Rec.Adder.nodeGates, treeAdder]
    · rw [recA2BQBody, dite_eq_right hn]
      exact treeLeaf (by omega) (Rec.treeSum_leaf _ (by omega)) (Rec.treeSum_leaf _ (by omega))

/-- The final flag, tape count, output dimensions and output positions pass the builder checks. -/
theorem recA2BQ_buildOk (n k q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recA2BQRand n k) (recA2BQBody n k q) = true :=
  (treeSpec n k q).1

/-- Every output position selects a wire. -/
theorem recA2BQ_wellFormed (n k q : ℕ) : (recA2BQ n k q).WellFormed :=
  (treeSpec n k q).2.2.wf

/-- The layout covers every declared input share and random word. -/
theorem recA2BQ_complete (n k q : ℕ) : (recA2BQ n k q).Complete :=
  (treeSpec n k q).2.2.complete

/-- At `0 < q` and `2 * q ≤ 2 ^ k`, every tape gives the remainder of the sum of shares below `q`. -/
theorem recA2BQ_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  have h := (treeSpec n k q).2.2.value x ρ i hq hk (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hx j)
  rw [List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- At `0 < q`, `2 * q ≤ 2 ^ k` and input shares below `q`, both decoders agree. -/
theorem recA2BQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorEncoding n k).decode (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
      (residueEncoding n k q).decode (x 0) := by
  apply BitVec.eq_of_toNat_eq
  refine (recA2BQ_toNat n k q hq hk x ρ i hx).trans ?_
  exact ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
    ((Nat.mod_lt _ hq).trans_le (by omega)))).symm

/-- SNI holds at the full order for arbitrary word inputs. -/
theorem recA2BQ_isSNI (n k q : ℕ) :
    IsSNI ((recA2BQ n k q).toGadget (wordInterp k)) (n - 1) :=
  (treeSpec n k q).2.2.secure

/-- The recursive conversion satisfies PINI at each order. -/
theorem recA2BQ_isPINI (n k q t : ℕ) :
    IsPINI ((recA2BQ n k q).toGadget (wordInterp k)) t :=
  (recA2BQ_isSNI n k q).isPINI_each_order t

/-- Canonical input sharings protect against one fewer probe than shares. -/
theorem recA2BQ_isProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k) :
    IsResidueProbingSecure q (recA2BQ (n + 1) k q) n :=
  probing_of_isNI hk (recA2BQ_isSNI (n + 1) k q).isNI

/-- At `0 < q ≤ 2 ^ k` and two or more shares, sampling all word representatives
gives full probing security precisely when `q` divides the number `2^k` of possible word values. -/
theorem recA2BQ_probing_iff (n k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k) :
    IsProbingSecure ((recA2BQ (n + 2) k q).toGadget (wordInterp k))
      (residueEncoding (n + 2) k q) (n + 1) ↔ q ∣ 2 ^ k := by
  rw [← residueEncoding_private_iff n hk]
  exact ⟨private_of_probing ((recA2BQ_complete (n + 2) k q).inputsProbeable _),
    (recA2BQ_isSNI (n + 2) k q).isProbingSecure⟩

/-- Gates and random words are sums over the internal nodes. -/
theorem recA2BQ_cost (n k q : ℕ) :
    (recA2BQ n k q).size = recA2BQGates n k ∧
    (recA2BQ n k q).randCount = recA2BQRand n k :=
  ⟨(treeSpec n k q).2.1, rfl⟩

end Masking.PINIModQ
