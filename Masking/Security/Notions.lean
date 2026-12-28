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
  Separate output requests count towards the total probe budget only.
* `Masking.IsPINI G t`: `t`-probe-isolating non-interference (Cassiers, Standaert, 2020).
  The simulation uses share indices, the same for all inputs.
* `Masking.Implements G encIn encOut f`: functional correctness.

## Implementation notes

The set `P` can include any wire, including an output wire. In `IsSNI` and `IsPINI`
each member of `P` counts as an internal probe. The second set counts output positions
for SNI and common indices for PINI, even if several positions name the same wire.

All four security conditions hold at order zero. An empty tape type makes the count
comparisons and the correctness condition vacuous. A tape with zero random coordinates
has one value, the empty function.

The decision procedures use the `Fintype` and `DecidableEq` instances listed below.
Exhaustive evaluation requires executable enumerations, equality tests and gadget data.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

/-- For every input tuple and tape, decoding each output gives `f` on the decoded inputs.
An output sampling law requires a separate statement. -/
def Implements (G : Gadget ι κ nI nO V R W) (encIn : Encoding nI V) (encOut : Encoding nO V)
    (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, encOut.decode (G.output x r k) = f (fun i => encIn.decode (x i)) k

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Compare each joint observation of at most `t` wires across secret vectors.
For a surjective input decoder and nonempty randomness, the experiment samples the
input sharings and the tape independently and uniformly. A comparison with an empty
experiment holds automatically. -/
def IsProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (enc : Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.obs P (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.obs P (fun i => (p.1 i).1) p.2)

/-- Tight non-interference. Each input supplies at most the actual number of probes. -/
def IsNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs P) S

/-- Strong non-interference. The budget counts all internal probes and all requested
output positions together. Each input supplies at most the number of internal probes. -/
def IsSNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ (P : Finset W) (O : Finset (κ × Fin nO)), P.card + O.card ≤ t →
    ∃ S : ι → Finset (Fin nI),
      (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P ∪ G.outWires O)) S

/-- `t`-probe-isolating non-interference.
All sharings have the same share count. The indices in `A` select positions on every
output. Each input supplies `A ∪ B` for one common extra set `B` of size at most `|P|`. -/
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
