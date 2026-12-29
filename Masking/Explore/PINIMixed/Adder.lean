/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Cells

/-!
# Addition of Boolean-shared words through the arithmetic domain

The network `convAdder B A` adds two Boolean-shared words: a Boolean to arithmetic conversion `B`
on each operand, the share-wise addition, and an arithmetic to Boolean conversion `A`. The two
conversions are arbitrary values of `Masking.PINIMixed.Conv`.

## Main statements

For arbitrary conversions with the hypotheses "is `t`-PINI" and "implements the conversion":

* `convAdder_wellTyped`, `convAdder_implements`: the network is well typed and its last sharing
  is a Boolean sharing of `x + y`.
* `convAdder_isPINI`: the network is `t`-PINI.
* `convAdder_isProbingSecure`: with `n + 1` shares it is `t`-probing secure for `t ≤ n`.
* `convAdder_gates` and `convAdder_rands` sum the declared costs. The cardinality theorem
  `convAdder_card_rand` assumes `B.RandOk` and `A.RandOk`.

Instances: `coronCgvAdder_*` (each share count, order `n - 1`) and `goubinAdder_*` (two shares,
`5 * k + 21` gates for `1 ≤ k` and three random words).
-/

@[expose] public section

namespace Masking

namespace PINIMixed

variable {n k : ℕ}

/-- The index type of the sharings of `convAdder`: the two inputs, the two arithmetic sharings,
the arithmetic sum, and the Boolean sum. -/
abbrev AdderIdx : Type := (((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1

/-- The adder through the arithmetic domain: `B` on `x`, `B` on `y`, share-wise addition, `A`. -/
def convAdder (B A : Conv n k) : MNet n k (Fin 2) AdderIdx :=
  (((MNet.nil.snoc B.b2aCell fun _ => (0 : Fin 2)).snoc B.b2aCell fun _ => .inl 1).snoc
    (addCell n k) fun a => if a = 0 then .inl (.inr 0) else .inr 0).snoc
    A.a2bCell fun _ => .inr 0

/-- The index of the Boolean sharing of the sum. -/
abbrev adderOut : Fin 1 → AdderIdx := fun _ => .inr 0

/-- The cells of the adder. -/
theorem convAdder_cells (B A : Conv n k) :
    (convAdder B A).cells = [B.b2aCell, B.b2aCell, addCell n k, A.a2bCell] := rfl

/-- The adder is well typed for Boolean inputs. -/
theorem convAdder_wellTyped (B A : Conv n k) : (convAdder B A).WellTyped fun _ => .bool := by
  refine ⟨⟨⟨⟨trivial, fun _ => rfl⟩, fun _ => rfl⟩, fun a => ?_⟩, fun _ => rfl⟩
  by_cases ha : a = 0 <;> simp [ha, MNet.dom]

/-- The last sharing of the adder is in the Boolean domain. -/
theorem convAdder_dom_out (B A : Conv n k) (m : Fin 1) :
    (convAdder B A).dom (fun _ => .bool) (adderOut m) = .bool := rfl

/-- The composed function of the adder gives `x + y` at the last sharing. -/
theorem convAdder_eval (B A : Conv n k) (s : Fin 2 → BitVec k) (m : Fin 1) :
    (convAdder B A).eval s (adderOut m) = s 0 + s 1 := rfl

/-- **Function.** The adder computes `x + y` on Boolean sharings. -/
theorem convAdder_implements {B A : Conv n k} (hB : B.IsB2A) (hA : A.IsA2B) :
    Implements ((convAdder B A).gadget adderOut) (xorEncoding n k) (xorEncoding n k)
      fun s _ => s 0 + s 1 := by
  refine (convAdder B A).implementsWith_gadget (fun _ => .bool) (convAdder_wellTyped B A)
    (fun C hC => ?_) adderOut
  rw [convAdder_cells] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact hB
  · exact hB
  · exact addCell_correct n k
  · exact hA

/-- Each cell of the adder is `t`-PINI if the two conversions are `t`-PINI. -/
theorem convAdder_cells_isPINI {B A : Conv n k} {t : ℕ} (hB : IsPINI B.gadget t)
    (hA : IsPINI A.gadget t) : ∀ C ∈ (convAdder B A).cells, C.IsPINI t := by
  intro C hC
  rw [convAdder_cells] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact hB
  · exact hB
  · exact addCell_isPINI n k t
  · exact hA

/-- **Security.** The adder is `t`-PINI if the two conversions are `t`-PINI.
Probes cover the network inputs and all wires of the four cells. -/
theorem convAdder_isPINI {B A : Conv n k} {t : ℕ} (hB : IsPINI B.gadget t)
    (hA : IsPINI A.gadget t) : IsPINI ((convAdder B A).gadget adderOut) t :=
  (convAdder B A).isPINI_gadget (convAdder_cells_isPINI hB hA) adderOut

/-- **Security.** With `n + 1` shares and `t ≤ n`, the adder is `t`-probing secure. -/
theorem convAdder_isProbingSecure {n : ℕ} {B A : Conv (n + 1) k} {t : ℕ} (ht : t ≤ n)
    (hB : IsPINI B.gadget t) (hA : IsPINI A.gadget t) :
    IsProbingSecure ((convAdder B A).gadget adderOut) (xorEncoding (n + 1) k) t :=
  (convAdder B A).isProbingSecure_bool ht (convAdder_cells_isPINI hB hA) adderOut

/-- The declared gate counts add. A conversion from a circuit contributes its circuit size. -/
theorem convAdder_gates (B A : Conv n k) :
    (convAdder B A).gates = 2 * B.gates + n + A.gates := by
  have h := addCell_gates n k
  change 0 + B.gates + B.gates + (addCell n k).gates + A.gates = _
  omega

/-- **Cost.** All random words of the adder are random words of the three conversions. -/
theorem convAdder_rands (B A : Conv n k) : (convAdder B A).rands = 2 * B.rands + A.rands := by
  change 0 + B.rands + B.rands + 0 + A.rands = _
  omega

/-- **Cost.** The adder tape cardinality when both conversions satisfy `RandOk`. -/
theorem convAdder_card_rand {B A : Conv n k} (hB : B.RandOk) (hA : A.RandOk) :
    Fintype.card (convAdder B A).toNetwork.Rand = (2 ^ k) ^ (2 * B.rands + A.rands) := by
  rw [← convAdder_rands]
  refine (convAdder B A).card_rand fun C hC => ?_
  rw [convAdder_cells] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact hB
  · exact hB
  · exact MCell.ofCircuit_randOk ..
  · exact hA

/-! ### Each share count: Coron's conversion and the conversion of CGV -/

/-- The adder with `coronB2A` and `cgvA2B`, for each share count. -/
abbrev coronCgvAdder (n k : ℕ) : MNet n k (Fin 2) AdderIdx :=
  convAdder (Conv.coron n k) (Conv.cgv n k)

theorem coronCgvAdder_implements (n k : ℕ) :
    Implements ((coronCgvAdder n k).gadget adderOut) (xorEncoding n k) (xorEncoding n k)
      fun s _ => s 0 + s 1 :=
  convAdder_implements (Conv.coron_isB2A n k) (Conv.cgv_isA2B n k)

/-- The adder through the arithmetic domain is `(n - 1)`-PINI for each share count `n`. -/
theorem coronCgvAdder_isPINI (n k : ℕ) :
    IsPINI ((coronCgvAdder n k).gadget adderOut) (n - 1) :=
  convAdder_isPINI (Conv.coron_isPINI n k _) (Conv.cgv_isPINI n k _)

/-- The adder through the arithmetic domain is `n`-probing secure with `n + 1` shares. -/
theorem coronCgvAdder_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((coronCgvAdder (n + 1) k).gadget adderOut) (xorEncoding (n + 1) k) n :=
  convAdder_isProbingSecure le_rfl (Conv.coron_isPINI _ k _) (Conv.cgv_isPINI _ k _)

theorem coronCgvAdder_gates (n k : ℕ) :
    (coronCgvAdder n k).gates = 2 * (coronGates n + 1) + n + (cgvA2BGates n k + 1) := by
  rw [convAdder_gates, Conv.coron_gates, Conv.cgv_gates]

theorem coronCgvAdder_rands (n k : ℕ) :
    (coronCgvAdder n k).rands = 2 * coronRand n + cgvA2BRand n k :=
  convAdder_rands _ _

/-! ### Two shares, first order: the conversions with one random word -/

/-- The two-share adder with the conversions that use one random word. -/
abbrev goubinAdder (k : ℕ) : MNet 2 k (Fin 2) AdderIdx :=
  convAdder (Conv.goubinB2A k) (Conv.goubinA2B k)

theorem goubinAdder_implements (k : ℕ) :
    Implements ((goubinAdder k).gadget adderOut) (xorEncoding 2 k) (xorEncoding 2 k)
      fun s _ => s 0 + s 1 :=
  convAdder_implements (Conv.goubinB2A_isB2A k) (Conv.goubinA2B_isA2B k)

/-- The two-share adder is PINI for each order. The security content is the order one. -/
theorem goubinAdder_isPINI (k t : ℕ) : IsPINI ((goubinAdder k).gadget adderOut) t :=
  convAdder_isPINI (Conv.goubinB2A_isPINI k t) (Conv.goubinA2B_isPINI k t)

/-- The two-share adder is first-order probing secure. -/
theorem goubinAdder_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinAdder k).gadget adderOut) (xorEncoding 2 k) 1 :=
  convAdder_isProbingSecure le_rfl (Conv.goubinB2A_isPINI k 1) (Conv.goubinA2B_isPINI k 1)

/-- The two-share adder has `5 * k + 21` gates for `1 ≤ k`. At width zero it has 26 gates. -/
theorem goubinAdder_gates (k : ℕ) (hk : 1 ≤ k) : (goubinAdder k).gates = 5 * k + 21 := by
  rw [convAdder_gates, Conv.goubinB2A_gates, Conv.goubinA2B_gates k hk]
  omega

/-- The two-share adder uses three random words: one for each conversion. -/
theorem goubinAdder_rands (k : ℕ) : (goubinAdder k).rands = 3 := by
  rw [convAdder_rands, Conv.goubinB2A_rands, Conv.goubinA2B_rands]

/-- The random space of the two-share adder has `(2 ^ k) ^ 3` elements. -/
theorem goubinAdder_card_rand (k : ℕ) :
    Fintype.card (goubinAdder k).toNetwork.Rand = (2 ^ k) ^ 3 := by
  rw [convAdder_card_rand (Conv.ofCircuit_randOk _) (Conv.ofCircuit_randOk _),
    Conv.goubinB2A_rands, Conv.goubinA2B_rands]

end PINIMixed

end Masking
