/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.NI
public import Masking.Composition.PINI
public import Masking.Composition.RefreshMul
public import Masking.Composition.CircuitCell
public import Masking.Composition.Correctness
public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult

/-!
# Networks of the gadgets of the library

This file applies the composition theorems to small networks. In this file, `*` is the bitwise AND
of words (`&&&`) and `⊕` is the bitwise XOR (`^^^`).

* `Masking.squareRefresh`: the ISW product of a sharing `x` and of a refresh of `x`.
* `Masking.sumProduct`: the product `(x ⊕ y) * (x ⊕ z)` with one refresh. The two XOR cells use
  the same input `x`.
* `Masking.sumProductPINI`: the same product with a PINI multiplication. The multiplication
  cell is a network itself (`Masking.refreshMul`).

## Main statements

* `Masking.squareRefresh_isNI`, `Masking.squareRefresh_isSNI`: from the condition `SingleUse`.
* `Masking.sumProduct_isNI`, `Masking.sumProduct_isSNI`: from the condition `SinglePath`.
* `Masking.sumProduct_not_singleUse`, `Masking.sumProduct_singlePath`: for the decomposition in
  `sumProduct`, the condition `SingleUse` does not hold and the condition `SinglePath` holds.
* `Masking.sumProductPINI_isPINI`: from the PINI composition theorem.
* `Masking.squareRefresh_implements`, `Masking.sumProduct_implements`,
  `Masking.sumProductPINI_implements`: from the correctness theorem for networks and from the
  correctness of the cells.

## The scope of the statements

* **Outputs.** The NI statements and the PINI statement are about `toGadget`. The SNI statements
  and the correctness statements are about `select fun _ => .inr 0`: the only output is the final
  product. The selection keeps all wires, thus the adversary can probe the same wires. The SNI
  statements are not about `toGadget`. In `toGadget` each network input is also an output.
* **Parameters.** The statements hold for each number of shares `n` and each word size `k`. The
  order is `n - 1`. For `n ≤ 1` the order is zero, and for `k = 0` a word has one value only. Thus
  the security statements have content for `n ≥ 2` and `k ≥ 1`.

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

/-- The full refresh is functional: it keeps the secret. -/
theorem fullRefresh_keepsSecret (n k : ℕ) :
    (wordCell (fullRefresh n k)).KeepsSecret (xorEncoding n k) := by
  intro x r a b
  rw [Subsingleton.elim (α := Fin 1) a b]
  exact fullRefresh_implements n k x r b

/-! ### The product of a sharing with a refresh of the same sharing -/

/-- The ISW product of `x` and of a full refresh of `x`. -/
def squareRefresh (n k : ℕ) : Network (BitVec k) n (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) :=
  (Network.nil.snoc (wordCell (fullRefresh n k)) id).snoc (wordCell (iswMul n k))
    fun a => if a = 0 then .inl 0 else .inr 0

/-- Correctness: the final product is the bitwise AND of the secret with itself. -/
theorem squareRefresh_implements (n k : ℕ) :
    Implements ((squareRefresh n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => s 0 &&& s 0) :=
  (squareRefresh n k).implements_select (xorEncoding n k)
    (((), fun (s : Fin 1 → BitVec k) _ => s 0), fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1)
    ⟨⟨trivial, (fullRefresh_keepsSecret n k).implements (0 : Fin 1)⟩, iswMul_implements n k⟩ _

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

/-- The product of a sharing with a refresh of the same sharing is non-interfering. The probes are
all wires of the network. -/
theorem squareRefresh_isNI (n k : ℕ) : IsNI (squareRefresh n k).toGadget (n - 1) :=
  (squareRefresh n k).isNI (squareRefresh_cells_isNI n k) (squareRefresh_cells_out n k)
    (squareRefresh_singleUse n k)

/-- The product of a sharing with a refresh of the same sharing is strongly non-interfering, if the
only output is the final product. -/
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
are `x`, `y`, `z`. The cells are, in this sequence: the XOR of `x` and `y`, the XOR of `x` and `z`,
the refresh, and the ISW multiplication. The example comes from Figure 3 of the source. The
comparison of this decomposition with the figure was not examined in full. -/
def sumProduct (n k : ℕ) :
    Network (BitVec k) n (Fin 3) ((((Fin 3 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) :=
  (((Network.nil.snoc (wordCell (xorGadget n k)) fun a => if a = 0 then 0 else 1).snoc
    (wordCell (xorGadget n k)) fun a => if a = 0 then .inl 0 else .inl 2).snoc
    (wordCell (fullRefresh n k)) fun _ => .inl (.inr 0)).snoc
    (wordCell (iswMul n k)) fun a => if a = 0 then .inr 0 else .inl (.inr 0)

/-- Correctness: the final product is `(x ⊕ y) * (x ⊕ z)`. -/
theorem sumProduct_implements (n k : ℕ) :
    Implements ((sumProduct n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)) :=
  (sumProduct n k).implements_select (xorEncoding n k)
    ((((((), fun (s : Fin 2 → BitVec k) _ => s 0 ^^^ s 1),
      fun (s : Fin 2 → BitVec k) _ => s 0 ^^^ s 1),
      fun (s : Fin 1 → BitVec k) _ => s 0),
      fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1))
    ⟨⟨⟨⟨trivial, xorGadget_implements n k⟩, xorGadget_implements n k⟩,
      (fullRefresh_keepsSecret n k).implements (0 : Fin 1)⟩, iswMul_implements n k⟩ _

theorem sumProduct_cells (n k : ℕ) {C : Cell (BitVec k) n} (hC : C ∈ (sumProduct n k).cells) :
    C = wordCell (xorGadget n k) ∨ C = wordCell (fullRefresh n k) ∨
      C = wordCell (iswMul n k) := by
  have hl : (sumProduct n k).cells = [wordCell (xorGadget n k), wordCell (xorGadget n k),
      wordCell (fullRefresh n k), wordCell (iswMul n k)] := rfl
  rw [hl] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  tauto

/-- From each vertex to each cell there is at most one path that does not go through the refresh.
The mark `oneInput` examines only the number of inputs. `sumProduct_cells_strong` shows that each
marked cell of this network is SNI. -/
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

/-- The network `sumProduct` is non-interfering. The probes are all wires of the network. -/
theorem sumProduct_isNI (n k : ℕ) : IsNI (sumProduct n k).toGadget (n - 1) :=
  (sumProduct n k).isNI_of_singlePath oneInput (sumProduct_cells_isNI n k)
    (sumProduct_cells_strong n k) (sumProduct_singlePath n k)

/-- The network `sumProduct` is strongly non-interfering, if the only output is the final
product. -/
theorem sumProduct_isSNI (n k : ℕ) :
    IsSNI ((sumProduct n k).select fun _ : Fin 1 => .inr 0) (n - 1) :=
  (sumProduct n k).isSNI_of_singlePath oneInput (sumProduct_cells_isNI n k)
    (sumProduct_cells_strong n k) (sumProduct_singlePath n k) _
    fun _ => ⟨_, rfl, iswMul_isSNI n k⟩

/-- The network `sumProduct` does not have the Lean condition `SingleUse`: an input of each of the
two XOR cells reads `x`. This is a statement about this decomposition into cells and about the
definition `SingleUse`. -/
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

/-- Correctness of the PINI multiplication cell: it computes the bitwise AND of its inputs. -/
theorem piniMulCell_implements (n k : ℕ) :
    Implements (piniMulCell n k).gadget (xorEncoding n k) (xorEncoding n k)
      fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1 :=
  (refreshMul ((fullRefresh n k).toGadget (wordInterp k))
      ((iswMul n k).toGadget (wordInterp k))).implements_select (xorEncoding n k)
    (((), fun (s : Fin 1 → BitVec k) _ => s 0), fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1)
    ⟨⟨trivial, (fullRefresh_keepsSecret n k).implements (0 : Fin 1)⟩, iswMul_implements n k⟩ _

/-- The product `(x ⊕ y) * (x ⊕ z)` with the PINI multiplication. -/
def sumProductPINI (n k : ℕ) :
    Network (BitVec k) n (Fin 3) (((Fin 3 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) :=
  ((Network.nil.snoc (wordCell (xorGadget n k)) fun a => if a = 0 then 0 else 1).snoc
    (wordCell (xorGadget n k)) fun a => if a = 0 then .inl 0 else .inl 2).snoc
    (piniMulCell n k) fun a => if a = 0 then .inl (.inr 0) else .inr 0

/-- Correctness: the final product is `(x ⊕ y) * (x ⊕ z)`. -/
theorem sumProductPINI_implements (n k : ℕ) :
    Implements ((sumProductPINI n k).select fun _ : Fin 1 => .inr 0) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)) :=
  (sumProductPINI n k).implements_select (xorEncoding n k)
    (((((), fun (s : Fin 2 → BitVec k) _ => s 0 ^^^ s 1),
      fun (s : Fin 2 → BitVec k) _ => s 0 ^^^ s 1),
      fun (s : Fin 2 → BitVec k) _ => s 0 &&& s 1))
    ⟨⟨⟨trivial, xorGadget_implements n k⟩, xorGadget_implements n k⟩,
      piniMulCell_implements n k⟩ _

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
