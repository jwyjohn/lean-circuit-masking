/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.NI
public import Masking.Composition.PINI
public import Masking.Composition.RefreshMul
public import Masking.Composition.CircuitCell
public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult

/-!
# Networks of the gadgets of the library

This file applies the composition theorems to small networks, for each number of shares `n` and
each word size `k`.

* `Masking.squareRefresh`: the ISW product of a sharing `x` and of a refresh of `x`.
* `Masking.sumProduct`: the product `(x ⊕ y) * (x ⊕ z)` with one refresh. This is the circuit of
  Figure 3b of Cassiers and Standaert.
* `Masking.sumProductPINI`: the same product with a PINI multiplication. The multiplication
  cell is a network itself (`Masking.refreshMul`).

## Main statements

* `Masking.squareRefresh_isNI`, `Masking.squareRefresh_isSNI`: from the condition `SingleUse`.
* `Masking.sumProduct_isSNI`: from the condition `SinglePath`.
* `Masking.sumProduct_not_singleUse`: the condition `SingleUse` is false for this network, because
  the two XOR cells use `x`. Thus Proposition 1 of the source, with the condition as it is
  written, does not apply to the circuit of Figure 3b. Proposition 7 applies.
* `Masking.sumProductPINI_isPINI`: from the PINI composition theorem.

## References

* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

open Network

/-! ### The refresh cell -/

/-- The mark for the refresh cells of this file: the cell has one input. -/
def oneInput {V : Type} {n : ℕ} (C : Cell V n) : Bool := Fintype.card C.In == 1

theorem fullRefresh_isRefresh (n k : ℕ) : (wordCell (fullRefresh n k)).IsRefresh (n - 1) :=
  ⟨inferInstanceAs (Subsingleton (Fin 1)), fullRefresh_isSNI n k⟩

/-! ### The product of a sharing with a refresh of the same sharing -/

/-- The ISW product of `x` and of a full refresh of `x`. -/
def squareRefresh (n k : ℕ) : Network (BitVec k) n (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
  (Network.nil.snoc (wordCell (fullRefresh n k)) id).snoc (wordCell (iswMul n k))
    fun a => if a = 0 then .inl 0 else .inr 0

/-- Correctness: the network computes the AND of the secret with itself. -/
theorem squareRefresh_implements (n k : ℕ) :
    Implements ((squareRefresh n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => s 0 &&& s 0) := by
  intro x r i
  refine (iswMul_implements n k _ r.2 0).trans ?_
  exact congrArg ((xorEncoding n k).decode (x 0) &&& ·) (fullRefresh_implements n k x r.1.2 0)

/-- Each use of a sharing goes to a refresh, or it is the only other use. -/
theorem squareRefresh_singleUse (n k : ℕ) : (squareRefresh n k).SingleUse (n - 1) := by
  rintro ((⟨⟨⟩⟩ | a) | a) ((⟨⟨⟩⟩ | b) | b) he h₁ h₂
  · exact (h₁ (fullRefresh_isRefresh n k)).elim
  · exact (h₁ (fullRefresh_isRefresh n k)).elim
  · exact (h₂ (fullRefresh_isRefresh n k)).elim
  · have key : ∀ a b : Fin 2, (if a = 0 then (.inl 0 : Fin 1 ⊕ Fin 1) else .inr 0) =
        (if b = 0 then .inl 0 else .inr 0) → a = b := by decide
    exact congrArg Sum.inr (key a b (Sum.inl_injective he))

/-- The two cells: the refresh and the multiplication. -/
theorem squareRefresh_cells (n k : ℕ) :
    (squareRefresh n k).cells = [wordCell (fullRefresh n k), wordCell (iswMul n k)] := rfl

theorem squareRefresh_cells_isNI (n k : ℕ) :
    ∀ C ∈ (squareRefresh n k).cells, C.IsNI (n - 1) := by
  intro C hC
  rw [squareRefresh_cells, List.mem_pair] at hC
  rcases hC with rfl | rfl
  · exact (fullRefresh_isSNI n k).isNI
  · exact (iswMul_isSNI n k).isNI

theorem squareRefresh_cells_out (n k : ℕ) :
    ∀ C ∈ (squareRefresh n k).cells, Subsingleton C.Out := by
  intro C hC
  rw [squareRefresh_cells, List.mem_pair] at hC
  rcases hC with rfl | rfl <;> exact inferInstanceAs (Subsingleton (Fin 1))

/-- The product of a sharing with a refresh of the same sharing is non-interfering. -/
theorem squareRefresh_isNI (n k : ℕ) : IsNI (squareRefresh n k).toGadget (n - 1) :=
  (squareRefresh n k).isNI (squareRefresh_cells_isNI n k) (squareRefresh_cells_out n k)
    (squareRefresh_singleUse n k)

/-- The product of a sharing with a refresh of the same sharing is strongly non-interfering. -/
theorem squareRefresh_isSNI (n k : ℕ) :
    IsSNI ((squareRefresh n k).select fun _ : Fin 1 => .inr 0) (n - 1) :=
  (squareRefresh n k).isSNI (squareRefresh_cells_isNI n k) (squareRefresh_cells_out n k)
    (squareRefresh_singleUse n k) _ fun _ => ⟨_, rfl, iswMul_isSNI n k⟩

/-- The product of a sharing with a refresh of the same sharing is probing secure. -/
theorem squareRefresh_isProbingSecure (n k : ℕ) :
    IsProbingSecure (squareRefresh (n + 1) k).toGadget (xorEncoding (n + 1) k) n :=
  (squareRefresh_isNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-! ### The product of two sums with a common term -/

/-- The product `(x ⊕ y) * (x ⊕ z)` with a full refresh of the first factor. The network inputs
are `x`, `y`, `z`. This is the circuit of Figure 3b of the source. -/
def sumProduct (n k : ℕ) :
    Network (BitVec k) n (Fin 3) ((((Fin 3 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) :=
  (((Network.nil.snoc (wordCell (xorGadget n k)) fun a => if a = 0 then 0 else 1).snoc
    (wordCell (xorGadget n k)) fun a => if a = 0 then .inl 0 else .inl 2).snoc
    (wordCell (fullRefresh n k)) fun _ => .inl (.inr 0)).snoc
    (wordCell (iswMul n k)) fun a => if a = 0 then .inr 0 else .inl (.inr 0)

/-- Correctness: the network computes `(x ⊕ y) * (x ⊕ z)`. -/
theorem sumProduct_implements (n k : ℕ) :
    Implements ((sumProduct n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)) := by
  intro x r i
  refine (iswMul_implements n k _ r.2 0).trans (congrArg₂ (· &&& ·) ?_ ?_)
  · exact (fullRefresh_implements n k _ r.1.2 0).trans (xorGadget_implements n k _ r.1.1.1.2 0)
  · exact xorGadget_implements n k _ r.1.1.2 0

theorem sumProduct_cells (n k : ℕ) {C : Cell (BitVec k) n} (hC : C ∈ (sumProduct n k).cells) :
    C = wordCell (xorGadget n k) ∨ C = wordCell (fullRefresh n k) ∨
      C = wordCell (iswMul n k) := by
  have hl : (sumProduct n k).cells = [wordCell (xorGadget n k), wordCell (xorGadget n k),
      wordCell (fullRefresh n k), wordCell (iswMul n k)] := rfl
  rw [hl] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  tauto

/-- From each vertex to each cell there is at most one path that does not go through the
refresh. -/
theorem sumProduct_singlePath (n k : ℕ) : (sumProduct n k).SinglePath oneInput :=
  of_decide_eq_true rfl

theorem sumProduct_cells_isNI (n k : ℕ) : ∀ C ∈ (sumProduct n k).cells, C.IsNI (n - 1) := by
  intro C hC
  rcases sumProduct_cells n k hC with rfl | rfl | rfl
  · exact xorGadget_isNI n k _
  · exact (fullRefresh_isSNI n k).isNI
  · exact (iswMul_isSNI n k).isNI

theorem sumProduct_cells_strong (n k : ℕ) :
    ∀ C ∈ (sumProduct n k).cells, oneInput C = true → C.IsSNI (n - 1) := by
  intro C hC h
  rcases sumProduct_cells n k hC with rfl | rfl | rfl
  · exact absurd h (by simp [oneInput])
  · exact fullRefresh_isSNI n k
  · exact iswMul_isSNI n k

/-- The circuit of Figure 3b of the source is non-interfering. -/
theorem sumProduct_isNI (n k : ℕ) : IsNI (sumProduct n k).toGadget (n - 1) :=
  (sumProduct n k).isNI_of_singlePath oneInput (sumProduct_cells_isNI n k)
    (sumProduct_cells_strong n k) (sumProduct_singlePath n k)

/-- The circuit of Figure 3b of the source is strongly non-interfering. -/
theorem sumProduct_isSNI (n k : ℕ) :
    IsSNI ((sumProduct n k).select fun _ : Fin 1 => .inr 0) (n - 1) :=
  (sumProduct n k).isSNI_of_singlePath oneInput (sumProduct_cells_isNI n k)
    (sumProduct_cells_strong n k) (sumProduct_singlePath n k) _
    fun _ => ⟨_, rfl, iswMul_isSNI n k⟩

/-- The circuit of Figure 3b does not have the condition `SingleUse`: the two XOR cells use the
input `x`. -/
theorem sumProduct_not_singleUse (n k t : ℕ) : ¬ (sumProduct n k).SingleUse t := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hx : ¬ (wordCell (xorGadget n k)).IsRefresh t := fun hr => h01 (hr.1.elim _ _)
  have he := h (.inl (.inl (.inl (.inr (0 : Fin 2))))) (.inl (.inl (.inr (0 : Fin 2)))) rfl hx hx
  cases he

/-! ### A PINI network with fan-out -/

/-- The PINI multiplication cell: the ISW multiplication after a full refresh of its first
input. -/
abbrev piniMulCell (n k : ℕ) : Cell (BitVec k) n :=
  ⟨Fin 2, Fin 1, _, _, (refreshMul ((fullRefresh n k).toGadget (wordInterp k))
    ((iswMul n k).toGadget (wordInterp k))).select (Sum.inr : Fin 1 → _)⟩

theorem piniMulCell_isPINI (n k : ℕ) : (piniMulCell n k).IsPINI (n - 1) :=
  (fullRefresh_isSNI n k).refresh_mul_isPINI (iswMul_isSNI n k)

/-- The product `(x ⊕ y) * (x ⊕ z)` with the PINI multiplication. -/
def sumProductPINI (n k : ℕ) :
    Network (BitVec k) n (Fin 3) (((Fin 3 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) :=
  ((Network.nil.snoc (wordCell (xorGadget n k)) fun a => if a = 0 then 0 else 1).snoc
    (wordCell (xorGadget n k)) fun a => if a = 0 then .inl 0 else .inl 2).snoc
    (piniMulCell n k) fun a => if a = 0 then .inl (.inr 0) else .inr 0

/-- Correctness: the network computes `(x ⊕ y) * (x ⊕ z)`. -/
theorem sumProductPINI_implements (n k : ℕ) :
    Implements ((sumProductPINI n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)) := by
  intro x r i
  refine (iswMul_implements n k _ r.2.2 0).trans (congrArg₂ (· &&& ·) ?_ ?_)
  · exact (fullRefresh_implements n k _ r.2.1.2 0).trans (xorGadget_implements n k _ r.1.1.2 0)
  · exact xorGadget_implements n k _ r.1.2 0

/-- The network with the PINI multiplication is probe-isolating non-interfering. The theorem needs
no condition on the uses of `x`. -/
theorem sumProductPINI_isPINI (n k : ℕ) : IsPINI (sumProductPINI n k).toGadget (n - 1) := by
  refine (sumProductPINI n k).isPINI fun C hC => ?_
  have hl : (sumProductPINI n k).cells = [wordCell (xorGadget n k), wordCell (xorGadget n k),
      piniMulCell n k] := rfl
  rw [hl] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact xorGadget_isPINI n k _
  · exact xorGadget_isPINI n k _
  · exact piniMulCell_isPINI n k

end Masking
