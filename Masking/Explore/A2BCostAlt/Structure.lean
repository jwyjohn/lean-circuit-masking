/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Wire

/-!
# Single wire security and closure

An observation is secure precisely when the secret permutes the finite sample space
before one fixed function. We also classify binary operations that preserve security
for every pair of individually secure signals with a common source of randomness.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ} {R V W : Type} [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Normal form with a fixed observation at secret zero and a permutation per secret. -/
theorem secure_iff_permutation (f : BitVec k → BitVec k → R → V) :
    Secure f ↔ ∃ σ : BitVec k → Equiv.Perm (BitVec k × R),
      ∀ x p, sample f x p = sample f 0 (σ x p) := by
  constructor
  · intro h
    choose σ hs using fun x => (h x 0).exists_equiv
    exact ⟨σ, fun x p => (hs x p).symm⟩
  · rintro ⟨σ, hs⟩ x y
    apply sameDist_of_equiv ((σ x).trans (σ y).symm)
    intro p
    rw [hs y, hs x]
    simp

/-- A deterministic function of one secure observation is secure. -/
theorem Secure.map {f : BitVec k → BitVec k → R → V} (hf : Secure f) (g : V → W) :
    Secure (fun a r ρ => g (f a r ρ)) := by
  obtain ⟨σ, h⟩ := (secure_iff_permutation f).mp hf
  exact (secure_iff_permutation _).mpr ⟨σ, fun x p => congrArg g (h x p)⟩

/-- Any binary gate preserves security of a jointly secure pair. -/
theorem secure_binary_of_joint {f g : Signal k}
    (h : Secure (fun a r γ => (f a r γ, g a r γ))) (op : BitVec k → BitVec k → V) :
    Secure (fun a r γ => op (f a r γ) (g a r γ)) := h.map (Function.uncurry op)

/-- The operation preserves security for all pairs of separately secure word wires. -/
def Preserves (op : BitVec k → BitVec k → BitVec k) : Prop :=
  ∀ f g : Signal k, Secure f → Secure g → Secure (fun a r γ => op (f a r γ) (g a r γ))

private theorem corner {op : BitVec k → BitVec k → BitVec k}
    (hk : 0 < k) (h : Preserves op) (a b c d : BitVec k) :
    op a c = op a d ∨ op a c = op b c := by
  let pick (u v w : BitVec k) := if w.getLsbD 0 then v else u
  let f : Signal k := fun _ _ γ => pick a b γ
  let g : Signal k := fun x r γ => pick c d ((x + r) ^^^ γ)
  have hf : Secure f := secure_second (fun _ γ => pick a b γ)
  have hg : Secure g :=
    (secure_triangular (z := fun x r γ => (x + r) ^^^ γ) (fun x r => triangular_pad _)).map
      (pick c d)
  obtain ⟨σ, he⟩ := (h f g hf hg 0 1).exists_equiv
  have e := he (0,0)
  generalize σ (0,0) = p at e
  simp only [sample, f, g, pick, BitVec.sub_add_cancel, BitVec.getLsbD_xor] at e
  cases hp : p.2.getLsbD 0 <;> rw [hp] at e
  · left
    simpa [hk] using e.symm
  · right
    simpa [hk] using e.symm

/-- Universal closure holds exactly for operations that ignore at least one argument. -/
theorem preserves_iff (op : BitVec k → BitVec k → BitVec k) (hk : 0 < k) :
    Preserves op ↔ (∀ a c d, op a c = op a d) ∨ (∀ a b c, op a c = op b c) := by
  constructor
  · intro h
    by_cases hr : ∀ a c d, op a c = op a d
    · exact Or.inl hr
    push Not at hr
    obtain ⟨a,c,d,hcd⟩ := hr
    have column (b x : BitVec k) : op a x = op b x := by
      by_cases hx : op a x = op a c
      · exact (corner hk h a b x d).resolve_left (fun he => hcd (hx.symm.trans he))
      · exact (corner hk h a b x c).resolve_left hx
    exact Or.inr fun u v x => (column u x).symm.trans (column v x)
  · rintro (h | h) f g hf hg
    · simp only [show ∀ a r γ, op (f a r γ) (g a r γ) = op (f a r γ) 0 from
        fun _ _ _ => h _ _ _]
      exact hf.map (fun x => op x 0)
    · simp only [show ∀ a r γ, op (f a r γ) (g a r γ) = op 0 (g a r γ) from
        fun _ _ _ => h _ _ _]
      exact hg.map (op 0)

/-- None of the five binary word gates preserves all pairs of secure signals. -/
theorem binary_gates (k : ℕ) (hk : 0 < k) :
    ¬ Preserves (k := k) (· ^^^ ·) ∧ ¬ Preserves (k := k) (· &&& ·) ∧
    ¬ Preserves (k := k) (· ||| ·) ∧ ¬ Preserves (k := k) (· + ·) ∧
    ¬ Preserves (k := k) (· - ·) := by
  have hn : BitVec.allOnes k ≠ 0 := by simp [BitVec.allOnes_eq_zero_iff, hk.ne']
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hk.ne' (by simpa using corner hk h 0 (BitVec.allOnes k) 0 (BitVec.allOnes k))
  · exact hk.ne' (by simpa using corner hk h (BitVec.allOnes k) 0 (BitVec.allOnes k) 0)
  · exact hk.ne' (by simpa using corner hk h 0 (BitVec.allOnes k) 0 (BitVec.allOnes k))
  · exact hk.ne' (by simpa using corner hk h 0 (BitVec.allOnes k) 0 (BitVec.allOnes k))
  · rcases (preserves_iff _ hk).mp h with h | h
    · exact hn (by simpa using h (BitVec.allOnes k) 0 (BitVec.allOnes k))
    · exact hn (by simpa using h (BitVec.allOnes k) 0 0)

end Masking.A2BCostAlt
