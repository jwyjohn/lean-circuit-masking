/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Simulatable
public import Masking.Security.Encoding

/-!
# Security notions in the probing model

This file defines the standard security notions for masked gadgets.
In each notion, the adversary selects a set of wires. The adversary sees the values on
these wires.

## Main definitions

* `Masking.IsProbingSecure G enc t`: `t`-probing security (Ishai, Sahai, Wagner, 2003).
  The values on each set of at most `t` wires have a distribution that does not depend on the
  secrets.
* `Masking.IsNI G t`: `t`-non-interference (Barthe et al., 2015).
  Each set `P` of at most `t` wires is simulatable from at most `|P|` shares of each input.
* `Masking.IsSNI G t`: `t`-strong non-interference (Barthe et al., 2016).
  The output shares in the probe set do not count for the number of input shares.
* `Masking.IsPINI G t`: `t`-probe-isolating non-interference (Cassiers, Standaert, 2020).
  The simulation uses share indices, the same for all inputs.
* `Masking.Implements G encIn encOut f`: functional correctness.

## Implementation notes

The probe set `P` in `IsNI` can contain each wire: input wires, internal wires, output wires.
In `IsSNI` and `IsPINI`, the adversary gives the output shares in a second set.
A probe on an output wire that is in `P` counts as an internal probe.

The definitions use the tight bound `|S i| ≤ |P|`, not `|S i| ≤ t`.

All notions are decidable when the types are finite. The decision procedure is exhaustive.
Thus it is usable only for very small gadgets.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

/-- Functional correctness: the gadget computes `f` on the secrets. -/
def Implements (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, encOut.decode (G.output x r k) = f (fun i => encIn.decode (x i)) k

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- `t`-probing security for the input encoding `enc`.
The inputs are independent and uniformly random sharings of the secrets. -/
def IsProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (enc : Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.obs P (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.obs P (fun i => (p.1 i).1) p.2)

/-- `t`-non-interference. -/
def IsNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs P) S

/-- `t`-strong non-interference. -/
def IsSNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P ∪ G.outWires O)) S

/-- `t`-probe-isolating non-interference.
The input sharings and the output sharings have the same number of shares. -/
def IsPINI [Fintype κ] (G : Gadget ι κ n n V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (A : Finset (Fin n)), P.card + A.card ≤ t →
    ∃ B : Finset (Fin n),
      B.card ≤ P.card ∧ Simulatable (G.obs (P ∪ G.outWiresAt A)) (fun _ => A ∪ B)

/-! ### Decidability -/

instance Implements.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V]
    (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Decidable (Implements G encIn encOut f) := by
  unfold Implements
  infer_instance

instance IsProbingSecure.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) (t : ℕ) :
    Decidable (IsProbingSecure G enc t) := by
  unfold IsProbingSecure
  infer_instance

instance IsNI.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (IsNI G t) := by
  unfold IsNI
  infer_instance

instance IsSNI.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V]
    [Fintype W] (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (IsSNI G t) := by
  unfold IsSNI
  infer_instance

instance IsPINI.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V] [Fintype W]
    (G : Gadget ι κ n n V R W) (t : ℕ) : Decidable (IsPINI G t) := by
  unfold IsPINI
  infer_instance

end

end Masking
