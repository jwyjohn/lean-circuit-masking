/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Conversions

/-!
# First-order composition with a shared random sample

The first stage gives a uniform intermediate sharing. Its output at
a fixed input is constant in the coins. Hence the second stage still
receives an independent pair of a sharing and a coin sample.
-/

@[expose] public section

namespace Masking

variable {ι κ μ V R W₁ W₂ : Type*} {m n l : ℕ}

/-- Run two gadgets with the same coins. All wires of both stages remain visible. -/
def Gadget.compShared (H : Gadget κ μ n l V R W₂) (G : Gadget ι κ m n V R W₁) :
    Gadget ι μ m l V R (W₁ ⊕ W₂) where
  wire w x r := (H.comp G).wire w x (r, r)
  out := (H.comp G).out

/-- The second stage uses the same random choices as the first stage. -/
theorem Gadget.output_compShared (H : Gadget κ μ n l V R W₂) (G : Gadget ι κ m n V R W₁)
    (x : ι → Fin m → V) (r : R) :
    (H.compShared G).output x r = H.output (G.output x r) r := rfl

variable [Fintype V] [DecidableEq V] [Fintype R]

private theorem secureWire {G : Gadget (Fin 1) κ m n V R W₁}
    {E : Encoding m V} (h : IsProbingSecure G E 1) (w : W₁) (s t : Fin 1 → V) :
    SameDist
      (fun p : ((i : Fin 1) → E.Sharing (s i)) × R => G.wire w (fun i => (p.1 i).val) p.2)
      (fun p : ((i : Fin 1) → E.Sharing (t i)) × R => G.wire w (fun i => (p.1 i).val) p.2) :=
  (h {w} (by simp) s t).comp (fun v => v ⟨w, by simp⟩)

variable [Nonempty R] {E : Encoding m V} {F : Encoding n V}
  {G : Gadget (Fin 1) (Fin 1) m n V R W₁} {H : Gadget (Fin 1) μ n l V R W₂}
  {f : V → V}

omit [Fintype V] [DecidableEq V] in
private theorem sharing_ne {E : Encoding m V} (he : E.IsSurjective) (s : V) :
    Nonempty (E.Sharing s) := by
  obtain ⟨x, hx⟩ := he s
  exact ⟨x, hx⟩

/-- Any observation of the second stage has its usual law at a uniform
input sharing. This includes observations of several wires in that stage. -/
theorem UniformOnSharings.shared_sample {Ω : Type*} [DecidableEq Ω]
    (hu : UniformOnSharings G E F f) (he : E.IsSurjective) (hf : F.IsSurjective)
    (hd : ∀ x r r', G.output x r = G.output x r')
    (s : Fin 1 → V) (obs : (Fin 1 → Fin n → V) → R → Ω) :
    SameDist
      (fun p : ((i : Fin 1) → E.Sharing (s i)) × R =>
        obs (G.output (fun i => (p.1 i).val) p.2) p.2)
      (fun p : (Fin 1 → F.Sharing (f (s 0))) × R => obs (fun i => (p.1 i).val) p.2) := by
  let A := (i : Fin 1) → E.Sharing (s i)
  have en (i : Fin 1) : Nonempty (E.Sharing (s i)) := sharing_ne he _
  have fn : Nonempty (F.Sharing (f (s 0))) := sharing_ne hf _
  obtain ⟨r₀⟩ := ‹Nonempty R›
  let y := fun a : A => G.output (fun i => (a i).val) r₀ 0
  have law : SameDist y (fun b : Fin 1 → F.Sharing (f (s 0)) => (b 0).val) := by
    have h := hu.2.2.2 s
    simp_rw [fun x r => hd x r r₀] at h
    exact ((sameDist_fst (R' := R) y).symm.trans h).trans
      (sameDist_comp_equiv (Equiv.funUnique (Fin 1) _) Subtype.val).symm
  have left (a : A) (r : R) :
      G.output (fun i => (a i).val) r = fun _ => y a := by
    rw [hd _ r r₀]
    funext i
    rw [Subsingleton.elim i 0]
  have right (b : Fin 1 → F.Sharing (f (s 0))) :
      (fun i => (b i).val) = (fun _ : Fin 1 => (b 0).val) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  simp_rw [left, right]
  exact law.bind (fun z => obs (fun _ => z))

/-- Two probing-secure stages can share coins at order one if the first
stage gives uniform sharings and its output is independent of the coin value
for every fixed input. -/
theorem IsProbingSecure.compShared (h₂ : IsProbingSecure H F 1) (h₁ : IsProbingSecure G E 1)
    (hu : UniformOnSharings G E F f) (he : E.IsSurjective) (hf : F.IsSurjective)
    (hd : ∀ x r r', G.output x r = G.output x r') :
    IsProbingSecure (H.compShared G) E 1 := by
  apply isProbingSecure_one_of_wire
  rintro (w | w) s t
  · exact secureWire h₁ w s t
  · have ns : Nonempty (F.Sharing (f (s 0))) := sharing_ne hf _
    have nt : Nonempty (F.Sharing (f (t 0))) := sharing_ne hf _
    exact (hu.shared_sample he hf hd s (H.wire w)).trans
      ((secureWire h₂ w (fun _ => f (s 0)) (fun _ => f (t 0))).trans
        (hu.shared_sample he hf hd t (H.wire w)).symm)

end Masking
