/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RefreshConversions
public import Masking.LowerBounds.Refresh.Uniformity

/-!
# Probing and output laws including empty sharings

With zero shares the only possible input decodes to zero. The output
and the observation of zero probes each have a single possible value.
For positive share counts use input privacy and SNI of the conversion.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

variable {n k : ℕ}

/-- Probing security at order `n - 1` and the uniform target law for each fixed input. -/
def Sampling (c : Circuit n k) (E F : Encoding n (BitVec k)) : Prop :=
  IsProbingSecure (c.toGadget (wordInterp k)) E (n - 1) ∧
    ∀ x, HasUniformOutput (c.toGadget (wordInterp k)) x 0 F (E.decode (x 0))

private theorem one_value {A B V : Type} [Fintype A] [Fintype B] [DecidableEq V] [Subsingleton V]
    (f : A → V) (g : B → V) : SameDist f g := by
  intro v
  have hf : ∀ a, f a = v := fun _ => Subsingleton.elim _ _
  have hg : ∀ b, g b = v := fun _ => Subsingleton.elim _ _
  simp [count, hf, hg, Nat.mul_comm]

private theorem sampling {c : Circuit n k} {E F : Encoding n (BitVec k)}
    (hi : Implements (c.toGadget (wordInterp k)) E F (fun x => x))
    (hs : IsSNI (c.toGadget (wordInterp k)) (n - 1))
    (hp : 0 < n → E.IsPrivate (n - 1)) (he : 0 < n → E.IsSurjective)
    (hf : F.IsShareBijective) : Sampling c E F := by
  cases n with
  | zero =>
    refine ⟨hs.isProbingSecure (fun _ _ _ _ => one_value _ _), fun _ => one_value _ _⟩
  | succ d =>
    exact ⟨hs.isProbingSecure (hp (by omega)), fun x =>
      hs.outputsSimulatable.hasUniformOutput hi hf (he (by omega)) 0
        (fun v => ⟨fun _ => v, rfl⟩) x⟩

/-- Both laws hold in either direction for every adder satisfying the transfer contract. -/
theorem Adder.sampling {op : Adder k} (sound : op.Sound) (n : ℕ) :
    Sampling (op.a2b n) (addEncoding n (BitVec k)) (xorEncoding n k) ∧
    Sampling (op.b2a n) (xorEncoding n k) (addEncoding n (BitVec k)) := by
  have a := (a2b_spec sound n).2.2
  obtain ⟨_, _, bi, bs⟩ := b2a_spec sound n
  refine ⟨Rec.sampling a.correct a.secure ?_ ?_ (xorEncoding_isShareBijective n k),
    Rec.sampling bi bs ?_ ?_ (addEncoding_isShareBijective n (BitVec k))⟩
  · cases n with
    | zero => omega
    | succ d => exact fun _ => addEncoding_isPrivate d (BitVec k)
  · cases n with
    | zero => omega
    | succ d => exact fun _ => addEncoding_isSurjective d (BitVec k)
  · cases n with
    | zero => omega
    | succ d => exact fun _ => xorEncoding_isPrivate d k
  · cases n with
    | zero => omega
    | succ d => exact fun _ => xorEncoding_isSurjective d k

end Rec

/-- The primary conversions protect against `n - 1` probes and sample uniform outputs. -/
theorem rec_sampling (n k : ℕ) :
    Rec.Sampling (recA2B n k) (addEncoding n (BitVec k)) (xorEncoding n k) ∧
    Rec.Sampling (recB2A n k) (xorEncoding n k) (addEncoding n (BitVec k)) :=
  Rec.Adder.sampling (Rec.prefix_sound k) n

/-- The same laws hold with pairwise refreshes at every propagate update. -/
theorem xorRec_sampling (n k : ℕ) :
    Rec.Sampling (xorRecA2B n k) (addEncoding n (BitVec k)) (xorEncoding n k) ∧
    Rec.Sampling (xorRecB2A n k) (xorEncoding n k) (addEncoding n (BitVec k)) :=
  Rec.Adder.sampling (xorRefreshAdder_sound k) n

end Masking.PINIConv
