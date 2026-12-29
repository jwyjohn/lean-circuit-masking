/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.PrefixSimulation

/-!
# PINI for prefix addition

A well-formed XOR identity refresh with SNI at order `n - 1` suffices
on the first operand. The second sharing passes through unchanged.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

section Refresh

variable {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
  (h : c.WellFormed)

/-- The prefix circuit supplies valid outputs after any well-formed first stage. -/
theorem prefixAfter_wellFormed : (prefixAfter c h).WellFormed :=
  seqCircuit_wellFormed _ _ _ (ksSecAdd_wellFormed n k)

/-- If the well-formed first stage covers all its shares and random words,
the composition covers every input share and declared random word. -/
theorem prefixAfter_complete (hc : c.Complete) : (prefixAfter c h).Complete :=
  seqCircuit_complete _ _ _ (onFirst_complete hc)

/-- The first circuit preserves the first secret. The prefix circuit computes the sum. -/
theorem prefixAfter_implements
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)) :
    Implements ((prefixAfter c h).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) :=
  seqCircuit_implements (wordInterp k) (ksSecAdd_implements n k) (onFirst_implements _ hc)

/-- An SNI first stage covers the separate requests on the first operand. -/
theorem prefixAfter_isPINI (hc : IsSNI (c.toGadget (wordInterp k)) (n - 1)) (t : ℕ) :
    IsPINI ((prefixAfter c h).toGadget (wordInterp k)) t :=
  (onFirst_seq_isPINI c h (readsRands_build 2 n n 1 _ (ksAddBody n k (ksRounds k)))
    hc (ksSecAdd_separateIndices n k)).each_order t

/-- The two costs are additive. The second operand passes through by wiring. -/
theorem prefixAfter_cost :
    (prefixAfter c h).size = c.size + (ksSecAdd n k).size ∧
    (prefixAfter c h).randCount = c.randCount + (ksSecAdd n k).randCount :=
  ⟨rfl, rfl⟩

end Refresh

/-- All output selections resolve to circuit wires. -/
theorem ksPiniAdd_wellFormed (n k : ℕ) : (ksPiniAdd n k).WellFormed := by
  unfold ksPiniAdd
  split
  · exact piniAdd_wellFormed n k
  exact prefixAfter_wellFormed _ _

/-- Each declared input share and each random word has a port. -/
theorem ksPiniAdd_complete (n k : ℕ) : (ksPiniAdd n k).Complete := by
  unfold ksPiniAdd
  split
  · exact piniAdd_complete n k
  exact prefixAfter_complete _ _ (MaskedCircuit.complete_build 1 n n 1 _ (fullRefreshBody n k))

/-- The output decodes to the sum for all share tuples and tapes. -/
theorem ksPiniAdd_implements (n k : ℕ) :
    Implements ((ksPiniAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [ksPiniAdd, ite_eq_left h]
    exact piniAdd_implements n k
  rw [ksPiniAdd, ite_eq_right h]
  exact prefixAfter_implements _ _ (fullRefresh_implements n k)

/-- The prefix addition with one operand refresh satisfies PINI at every order. -/
theorem ksPiniAdd_isPINI (n k t : ℕ) :
    IsPINI ((ksPiniAdd n k).toGadget (wordInterp k)) t := by
  by_cases h : k ≤ 1 ∨ n ≤ 1
  · rw [ksPiniAdd, ite_eq_left h]
    exact piniAdd_isPINI n k t
  rw [ksPiniAdd, ite_eq_right h]
  exact prefixAfter_isPINI _ _ (fullRefresh_isSNI n k) t

/-- With one more share than probes, Boolean input privacy gives probing security. -/
theorem ksPiniAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((ksPiniAdd (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (ksPiniAdd_isPINI (n + 1) k n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

end Masking.PINIJoined
