/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResiduePorts
public import Masking.Explore.PINIMixed.Robust
public import Masking.Gadgets.ModQ.B2A

/-!
# A registered residue-port conversion model

The circuit basis already uses one `ZMod q` random value at each random port. A value of
`ZMod q` is identified with a residue in `Fin q` by `residueFinEquiv`. Marking every circuit
gate as a register gives a concrete registered circuit. Its input interface is the bit-plane
interface of `secB2A`. The word extraction remains the semantic wrapper `residueB2AQ`.
-/

@[expose] public section

namespace Masking.PINIModQ

open Masking PINIMixed

/-- The registered bit-plane circuit for the residue B2A conversion. -/
abbrev residueB2AQ_registeredCore (n k q : ℕ) :
    RegisterCircuit (modSignature q) (Fin k) (Fin 1) n n :=
  PINIMixed.allReg (secB2A n k q)

/-- All gates of the registered residue core are register gates. -/
theorem residueB2AQ_registeredCore_regCount (n k q : ℕ) :
    (residueB2AQ_registeredCore n k q).regCount =
      (residueB2AQ_registeredCore n k q).size := by
  exact PINIMixed.regCount_allReg (secB2A n k q)

/-- The registered core computes the weighted sum of its input bit secrets. -/
theorem residueB2AQ_registeredCore_implements (n k q : ℕ) (hk : 1 ≤ k) :
    Implements ((residueB2AQ_registeredCore n k q).toGadget (modInterp q))
      (bitEncoding n (ZMod q)) (addEncoding n (ZMod q))
      (fun s _ => ∑ u : Fin k, 2 ^ (u : ℕ) * s u) := by
  simpa only [residueB2AQ_registeredCore, PINIMixed.allReg] using
    secB2A_implements n k q hk

/-- The registered residue core is robust PINI at every order. -/
theorem residueB2AQ_registeredCore_isRobustPINI_of_isPINI (n k q t : ℕ) [NeZero q]
    (h : IsPINI ((residueB2AQ_registeredCore n k q).toGadget (modInterp q)) t) :
    IsRobustPINI ((residueB2AQ_registeredCore n k q).toGadget (modInterp q))
      (residueB2AQ_registeredCore n k q).glitchExt t := by
  apply (PINIMixed.isRobustPINI_allReg_iff (secB2A n k q) (modInterp q) t).mpr
  exact h

/-- The registered core has the same number of independent residue ports as its unregistered
counterpart. -/
theorem residueB2AQ_registeredCore_portCount (n k q : ℕ) :
    (residueB2AQ_registeredCore n k q).randCount = k * (n * (n - 1)) :=
  secB2A_randCount n k q

/-- The random tape of the registered core has one `ZMod q` factor per residue port. -/
theorem residueB2AQ_registeredCore_tapeCard (n k q : ℕ) [NeZero q] :
    Fintype.card ((Fin (residueB2AQ_registeredCore n k q).randCount) → ZMod q) =
      q ^ (k * (n * (n - 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin, residueB2AQ_registeredCore_portCount, ZMod.card]

/-- The registered core has the exact gate count of `secB2A`. -/
theorem residueB2AQ_registeredCore_gateCount (n k q : ℕ) (hk : 1 ≤ k) :
    (residueB2AQ_registeredCore n k q).size + 2 * n =
      k * (ModQ.bitGates n + 2 * n) :=
  secB2A_size n k q hk

/-- The residue-port gadget used as the registered word-level semantic model. -/
noncomputable abbrev residueB2AQ_registered (n k q : ℕ) [NeZero q] := residueB2AQ n k q

/-- The singleton extension records one stable value for each semantic wire. -/
def residueB2AQ_registeredExt (n k q : ℕ) [NeZero q] :
    ResidueWire n k q → Finset (ResidueWire n k q) := fun w => {w}

/-- The registered word-level semantic model is robust PINI at every order. -/
theorem residueB2AQ_registered_isRobustPINI (n k q t : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsRobustPINI (residueB2AQ_registered n k q)
      (residueB2AQ_registeredExt n k q) t := by
  change IsRobustPINI (residueB2AQ n k q) (fun w => {w}) t
  exact isRobustPINI_singleton_iff.mpr (residueB2AQ_isPINI n k q t hk)

/-- The semantic registered model counts one register for each circuit gate. -/
def residueB2AQ_registeredRegisterCount (n k q : ℕ) : ℕ :=
  (secB2A n k q).size

/-- The semantic registered model has the declared register count. -/
theorem residueB2AQ_registeredRegisterCount_eq (n k q : ℕ) :
    residueB2AQ_registeredRegisterCount n k q = (secB2A n k q).size :=
  rfl

/-- In the all-register schedule every gate can occupy one register stage. -/
def residueB2AQ_registeredCoreDepth (n k q : ℕ) : ℕ :=
  (residueB2AQ_registeredCore n k q).size

/-- The declared all-register schedule has one stage per gate. -/
theorem residueB2AQ_registeredCore_depth_eq (n k q : ℕ) :
    residueB2AQ_registeredCoreDepth n k q =
      (residueB2AQ_registeredCore n k q).size :=
  rfl

end Masking.PINIModQ
