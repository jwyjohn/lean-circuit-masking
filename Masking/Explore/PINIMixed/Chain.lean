/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Composition
public import Masking.Security.MixedPINI.BCZCore
public import Masking.Gadgets.CGV14.Conversion
public import Masking.Security.MixedPINI.Conversions

/-!
# Chains of gadgets with different share counts

A network of the library (`Masking.Network`) has one share count. A chain is a sequence of
gadgets in which each stage can change the share count and the number of the sharings. The
notion `Masking.IsPINIOn` (PINI with share domains) composes along a chain.

## Main definitions

* `Masking.PINIMixed.Stage`: one gadget with the labels of its output shares.
* `Masking.PINIMixed.Chain`: a sequence of stages. `Chain.toGadget` is the sequential
  composition. `Chain.outLabel` gives the labels of the last sharing. `Chain.Secure` says that
  each stage has the notion `IsPINIOn` for the labels of its input and its output.

## Main statements

* `Masking.PINIMixed.Chain.isPINIOn`: a chain of `t`-PINI stages (with share domains) is
  `t`-PINI with share domains.
* `Masking.PINIMixed.Chain.isNI`: a chain satisfying `Chain.Secure` at order `t` with injective
  input labels is `t`-NI.
* `Masking.PINIMixed.remaskChain_isPINI`, `Masking.PINIMixed.remaskChain_implements`: an
  instance that changes the share count between two conversions. The chain has the stages
  `cgvA2B n k` (arithmetic to Boolean, `n` shares), `appendZero` (`n` to `n + 1` Boolean shares),
  and `bczCore n k` (`n + 1` Boolean shares to `n` arithmetic shares). It is `(n - 1)`-PINI in the
  usual sense for positive `n`, and it keeps the arithmetic secret.
* `Masking.PINIMixed.remaskChain_isProbingSecure`: with `n + 1` shares at each end,
  the chain protects the arithmetic secret against `n` probes.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

/-- One stage of a chain: a gadget from `a` sharings with `nI` shares to `b` sharings with `nO`
shares, with the labels of its output shares. -/
structure Stage (V D : Type) (a b nI nO : ℕ) where
  /-- The type of the randomness. -/
  Rand : Type
  /-- The index type of the wires. -/
  Wire : Type
  [fintypeRand : Fintype Rand]
  [decidableEqWire : DecidableEq Wire]
  /-- The gadget. -/
  gadget : Gadget (Fin a) (Fin b) nI nO V Rand Wire
  /-- The domain label of each output share. -/
  dOut : Fin nO → D

attribute [instance] Stage.fintypeRand Stage.decidableEqWire

/-- A chain of stages from `a` sharings with `nI` shares. The type `Chain V D a nI b nO` has the
chains that end with `b` sharings with `nO` shares. -/
inductive Chain (V D : Type) (a nI : ℕ) : ℕ → ℕ → Type 1
  /-- The chain without a stage. -/
  | nil : Chain V D a nI a nI
  /-- Append one stage. -/
  | snoc {b c nM nO : ℕ} (C : Chain V D a nI b nM) (S : Stage V D b c nM nO) :
      Chain V D a nI c nO

namespace Chain

variable {V D : Type} {a nI b nO : ℕ}

/-- The type of the randomness of a chain. -/
def Rand {b nO : ℕ} : Chain V D a nI b nO → Type
  | .nil => PUnit
  | .snoc C S => C.Rand × S.Rand

/-- The index type of the wires of a chain. -/
def Wire {b nO : ℕ} : Chain V D a nI b nO → Type
  | .nil => Fin a × Fin nI
  | .snoc C S => C.Wire ⊕ S.Wire

instance fintypeRand {b nO : ℕ} : (C : Chain V D a nI b nO) → Fintype C.Rand
  | .nil => inferInstanceAs (Fintype PUnit)
  | .snoc C S =>
    have := fintypeRand C
    inferInstanceAs (Fintype (C.Rand × S.Rand))

instance decidableEqWire {b nO : ℕ} : (C : Chain V D a nI b nO) → DecidableEq C.Wire
  | .nil => inferInstanceAs (DecidableEq (Fin a × Fin nI))
  | .snoc C S =>
    have := decidableEqWire C
    inferInstanceAs (DecidableEq (C.Wire ⊕ S.Wire))

/-- The gadget of a chain: the sequential composition of its stages. -/
def toGadget {b nO : ℕ} : (C : Chain V D a nI b nO) →
    Gadget (Fin a) (Fin b) nI nO V C.Rand C.Wire
  | .nil => Gadget.wiring (Fin a) nI V
  | .snoc C S => S.gadget.comp C.toGadget

/-- The labels of the last sharing, from the labels `dI` of the chain input. -/
def outLabel (dI : Fin nI → D) {b nO : ℕ} : Chain V D a nI b nO → Fin nO → D
  | .nil => dI
  | .snoc _ S => S.dOut

variable [DecidableEq V] [DecidableEq D]

/-- Each stage is `t`-PINI with share domains. The input labels of a stage are the output labels
of the stage before. -/
def Secure (dI : Fin nI → D) (t : ℕ) {b nO : ℕ} : Chain V D a nI b nO → Prop
  | .nil => True
  | .snoc C S => C.Secure dI t ∧ IsPINIOn S.gadget (C.outLabel dI) S.dOut t

/-- The chain without a stage is PINI with share domains for each order. -/
theorem isPINIOn_wiring (a : ℕ) (dI : Fin nI → D) (t : ℕ) :
    IsPINIOn (Gadget.wiring (Fin a) nI V) dI dI t :=
  isPINIOn_of_domain_local _ dI dI (fun w => dI w.2) (fun w _ _ h _ => h w.1 w.2 rfl)
    (fun _ _ => rfl) t

/-- **Chain composition.** A chain of stages that are `t`-PINI with share domains is `t`-PINI
with share domains. The share count can change at each stage. -/
theorem isPINIOn (C : Chain V D a nI b nO) (dI : Fin nI → D) {t : ℕ} (h : C.Secure dI t) :
    IsPINIOn C.toGadget dI (C.outLabel dI) t := by
  induction C with
  | nil => exact isPINIOn_wiring a dI t
  | snoc C S ih => exact h.2.comp (ih h.1)

/-- With injective labels on the chain input, a secure chain is `t`-NI. -/
theorem isNI (C : Chain V D a nI b nO) {dI : Fin nI → D} (hd : Function.Injective dI) {t : ℕ}
    (h : C.Secure dI t) : IsNI C.toGadget t :=
  (C.isPINIOn dI h).isNI hd

end Chain

/-! ### An instance: a change of the share count between two conversions -/

section Remask

variable (n k : ℕ)

/-- The chain `cgvA2B n k`, then `appendZero`, then `bczCore n k`: from `n` arithmetic shares to
`n` Boolean shares, to `n + 1` Boolean shares, and to `n` arithmetic shares. The domains are the
`n + 1` share indices of the middle sharing. -/
def remaskChain : Chain (BitVec k) (Fin (n + 1)) 1 n 1 n :=
  ((Chain.nil.snoc ⟨_, _, (cgvA2B n k).toGadget (wordInterp k), Fin.castSucc⟩).snoc
    ⟨_, _, appendZero (BitVec k) n, id⟩).snoc
    ⟨_, _, (bczCore n k).toGadget (wordInterp k), Fin.castSucc⟩

/-- Each stage of the chain has the notion for the order `n - 1`. -/
theorem remaskChain_secure (hn : 1 ≤ n) :
    (remaskChain n k).Secure Fin.castSucc (n - 1) :=
  ⟨⟨⟨trivial, (isPINIOn_iff_isPINI (Fin.castSucc_injective n)).mpr
      (IsSNI.isPINI_each_order (cgvA2B_isSNI n k) _)⟩,
    appendZero_isPINIOn (BitVec k) n (n - 1)⟩,
    bczCore_isPINIOn n k hn id (Fin.castSucc_injective n)⟩

/-- The chain is `(n - 1)`-PINI in the usual sense. The share count is `n`, then `n + 1`, then
`n`. -/
theorem remaskChain_isPINI (hn : 1 ≤ n) : IsPINI (remaskChain n k).toGadget (n - 1) :=
  (isPINIOn_iff_isPINI (d := Fin.castSucc) (Fin.castSucc_injective n)).mp
    ((remaskChain n k).isPINIOn Fin.castSucc (remaskChain_secure n k hn))

/-- PINI holds at each order. The chain guarantees privacy through `n - 1` probes. -/
theorem remaskChain_isPINI_each_order (hn : 1 ≤ n) (t : ℕ) :
    IsPINI (remaskChain n k).toGadget t :=
  (remaskChain_isPINI n k hn).each_order t

/-- With `n + 1` shares at both ends, any `n` probes in the whole chain are secure. -/
theorem remaskChain_isProbingSecure :
    IsProbingSecure (remaskChain (n + 1) k).toGadget (addEncoding (n + 1) (BitVec k)) n :=
  (remaskChain_isPINI_each_order (n + 1) k (by omega) n).isNI.isProbingSecure
    (addEncoding_isPrivate n (BitVec k))

/-- The chain keeps the arithmetic secret. -/
theorem remaskChain_implements (hn : 1 ≤ n) :
    Implements (remaskChain n k).toGadget (addEncoding n (BitVec k)) (addEncoding n (BitVec k))
      fun s => s := by
  intro x r l
  refine (bczCore_implements n k hn _ r.2 l).trans ?_
  refine (appendZero_implements n k _ r.1.2 l).trans ?_
  exact cgvA2B_implements n k _ r.1.1.2 l

end Remask

end PINIMixed

end Masking
