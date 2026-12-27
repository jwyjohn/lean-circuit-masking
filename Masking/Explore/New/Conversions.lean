/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Randomness
public import Masking.Gadgets.HighOrderB2A

/-!
# Output laws for the four conversion circuits

The statements about uniform input use the same sampling convention as
`IsProbingSecure`. The fixed-input statements sample only circuit randomness.
-/

@[expose] public section

namespace Masking

variable {m n k : ℕ} {V W R : Type*}

/-- A unary gadget sends a uniform sharing of `s` to a uniform sharing of `f s`.
The coins, the input sharings of each secret and the target sharings of its
image must all be inhabited. The equality compares complete tuples. -/
def UniformOnSharings [Fintype V] [DecidableEq V] [Fintype R]
    (G : Gadget (Fin 1) (Fin 1) m n V R W) (E : Encoding m V)
    (F : Encoding n V) (f : V → V) : Prop :=
  Nonempty R ∧ E.IsSurjective ∧ (∀ s, Nonempty (F.Sharing (f s))) ∧
  ∀ s : Fin 1 → V, SameDist
    (fun p : ((i : Fin 1) → E.Sharing (s i)) × R => G.output (fun i => (p.1 i).val) p.2 0)
    (fun y : F.Sharing (f (s 0)) => y.val)

/-- A correct unary gadget with inhabited coins and a surjective input decoder
gives uniform output on uniform inputs when the secret function is surjective
and the gadget is probing secure at order `n - 1`. -/
theorem IsProbingSecure.uniform_on_sharings [Fintype V] [DecidableEq V] [Fintype R] [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) m n V R W} {E : Encoding m V} {F : Encoding n V} {f : V → V}
    (h : IsProbingSecure G E (n - 1)) (hc : Implements G E F (fun s i => f (s i)))
    (he : E.IsSurjective) (hf : Function.Surjective f) :
    UniformOnSharings G E F f := by
  refine ⟨inferInstance, he, ?_, h.uniform_output hc he 0 ?_⟩
  · intro s
    obtain ⟨x, hx⟩ := he s
    obtain ⟨r⟩ := ‹Nonempty R›
    exact ⟨G.output (fun _ => x) r 0, (hc _ r 0).trans (congrArg f hx)⟩
  · intro s
    obtain ⟨z, hz⟩ := hf s
    exact ⟨fun _ => z, hz⟩

/-- A correct conversion with inhabited coins and a surjective input decoder
sends uniform sharings to uniform sharings under order `n - 1` probing security. -/
theorem IsProbingSecure.uniform_conversion [Fintype V] [DecidableEq V] [Fintype R] [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) m n V R W} {E : Encoding m V} {F : Encoding n V}
    (h : IsProbingSecure G E (n - 1)) (hc : Implements G E F id) (he : E.IsSurjective) :
    UniformOnSharings G E F id :=
  h.uniform_on_sharings hc he Function.surjective_id

/-- Goubin B2A sends each uniform XOR sharing to a uniform sum sharing. -/
theorem goubinB2A_uniform (k : ℕ) :
    UniformOnSharings ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) id :=
  IsProbingSecure.uniform_conversion (goubinB2A_isProbingSecure k)
    (goubinB2A_implements k) (xorEncoding_isSurjective 1 k)

/-- Goubin A2B sends each uniform sum sharing to a uniform XOR sharing. -/
theorem goubinA2B_uniform (k : ℕ) :
    UniformOnSharings ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) id :=
  IsProbingSecure.uniform_conversion (goubinA2B_isProbingSecure k)
    (goubinA2B_implements k) (addEncoding_isSurjective 1 _)

/-- The two-word SNI variant preserves the uniform sharing law. -/
theorem goubinSNI_uniform (k : ℕ) :
    UniformOnSharings ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) id :=
  IsProbingSecure.uniform_conversion
    ((goubinSNI_isSNI k).isProbingSecure (xorEncoding_isPrivate 1 k))
    (goubinSNI_implements k) (xorEncoding_isSurjective 1 k)

/-- The two-word SNI variant samples a uniform sharing even for a fixed input. -/
theorem goubinSNI_uniform_fixed (x : Fin 1 → Fin 2 → BitVec k) :
    SameDist (fun r => ((goubinSNI k).toGadget (wordInterp k)).output x r 0)
      (fun y : (addEncoding 2 (BitVec k)).Sharing (xorSum (x 0)) => y.val) :=
  (goubinSNI_isSNI k).b2a_uniform (goubinSNI_implements k) x

/-- The one-word conversion also gives the uniform law at each fixed input. -/
theorem oneWordB2A_uniform_fixed (x : Fin 1 → Fin 2 → BitVec k) :
    SameDist (fun r => ((oneWordB2A k).toGadget (wordInterp k)).output x r 0)
      (fun y : (addEncoding 2 (BitVec k)).Sharing (xorSum (x 0)) => y.val) :=
  (oneWordB2A_isSNI k).b2a_uniform (oneWordB2A_implements k) x

/-- BCZ sends uniform XOR sharings to uniform sum sharings at every positive share count. -/
theorem bczB2A_uniform (n k : ℕ) :
    UniformOnSharings ((bczB2A (n + 1) k).toGadget (wordInterp k)) (xorEncoding (n + 1) k)
      (addEncoding (n + 1) (BitVec k)) id :=
  IsProbingSecure.uniform_conversion
    ((bczB2A_isSNI (n + 1) k (by omega)).isProbingSecure (xorEncoding_isPrivate n k))
    (bczB2A_implements (n + 1) k (by omega)) (xorEncoding_isSurjective n k)

/-- BCZ gives a uniform arithmetic sharing for each fixed Boolean sharing. -/
theorem bczB2A_uniform_fixed (x : Fin 1 → Fin (n + 1) → BitVec k) :
    SameDist (fun r => ((bczB2A (n + 1) k).toGadget (wordInterp k)).output x r 0)
      (fun y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0)) => y.val) :=
  (bczB2A_isSNI (n + 1) k (by omega)).b2a_uniform
    (bczB2A_implements (n + 1) k (by omega)) x

/-- The exact number of BCZ coin tuples for each valid output and fixed input.
Here `n + 1` is the number of shares. -/
theorem bczB2A_count (x : Fin 1 → Fin (n + 1) → BitVec k)
    (y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0))) :
    count (fun r => ((bczB2A (n + 1) k).toGadget (wordInterp k)).output x r 0) y.val =
      (2 ^ k) ^ (bczRand (n + 1) - n) := by
  have h := (bczB2A_isSNI (n + 1) k (by omega)).b2a_count
    (bczB2A_implements (n + 1) k (by omega)) x y
  have hn : n ≤ bczRand (n + 1) := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [bczRand]; omega
  rw [Fintype.card_fun, Fintype.card_fin, Conversion.word_card] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 ^ k) ^ n by positivity)
  rw [← pow_add, Nat.sub_add_cancel hn]
  exact h

end Masking
