/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ReverseLaw
public import Masking.Explore.PINIModQ.OutputFit
public import Masking.LowerBounds.AndCount.TrivialB2A

/-!
# Exact domain of the registered B2A for every positive modulus

When the modulus exceeds the alphabet, the output projection leaves
all bits in place. Every additive word sharing still occurs. The
output fit theorem then excludes correctness at nontrivial sizes.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline

namespace RegReverse

variable {n k q : ℕ}

/-- The projection keeps the full word for an oversized modulus. -/
theorem wide (h : 2^k < q) (x : BitVec k) : x &&& bits k q = x := by
  by_cases hk : k = 0
  · subst k
    exact Subsingleton.elim _ _
  have e := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).mpr h
  have v : BitVec.ofNat k (2^Nat.clog 2 q) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 e.le)]
    rfl
  rw [bits,← BitVec.ofNat_sub_ofNat_of_le (2^Nat.clog 2 q) 1 (Nat.one_lt_two_pow hk)
    (Nat.two_pow_pos _),v]
  simp [BitVec.neg_one_eq_allOnes]

private theorem over (h : 2^k < q) (x : Fin 1 → Words (n+1) k) :
    SameDist (fun r => ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k))).output x r 0)
      (fun r => ((recB2A (n+1) k).toGadget (wordInterp k)).output x r 0) := by
  let a := robustRecB2A (n+1) k
  let f := fun r => (a.toGadget (regInterp (wordInterp k))).output x r 0
  have val (r : Words (robustB2AQ (n+1) k q).randCount k) :
      ((robustB2AQ (n+1) k q).toGadget (regInterp (wordInterp k))).output x r 0 =
        f (splitTape a.randCount 0 r).1 :=
    funext fun j => (robustB2AQ_output _ _ _ x r 0 j).trans (wide h _)
  rw [funext val]
  have e : SameDist (fun r => f (splitTape a.randCount 0 r).1) f :=
    (sameDist_comp_equiv (splitTape a.randCount 0) (fun p => f p.1)).trans (sameDist_fst f)
  exact e.trans (wordLaw _ _ x)

private theorem transfer {R S W U : Type} [Fintype R] [Fintype S] [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    {F : Gadget (Fin 1) (Fin 1) n n (BitVec k) S U}
    (hc : CorrectB2AQ q G)
    (law : ∀ x, SameDist (fun r => G.output x r 0) (fun r => F.output x r 0)) :
    CorrectB2AQ q F := by
  intro x r hx
  obtain ⟨s,hs⟩ := (law x).symm.exists_apply_eq r
  rw [← hs]
  exact hc x s hx

/-- At positive width and at least two shares, even the sum condition
forces a fitting modulus for this circuit. -/
theorem fit (hk : 0 < k) (hc : CorrectB2AQ q
    ((robustB2AQ (n+2) k q).toGadget (regInterp (wordInterp k)))) : q ≤ 2^k := by
  by_contra! h
  have u : CorrectB2AQ q ((recB2A (n+2) k).toGadget (wordInterp k)) := by
    rw [show n+2 = n+1+1 by rfl] at hc ⊢
    apply transfer hc
    exact over (n := n+1) h
  exact h.not_ge (fit_of_outputs hk u (recB2A_isSNI (n+2) k).outputsSimulatable)

end RegReverse

/-- Exact canonical correctness with no fit hypothesis. At width zero
the only secret is zero. A single share can represent its own secret. -/
theorem robustB2AQ_domain (n k q : ℕ) (hq : 0 < q) :
    (∀ x ρ, (xorSum (x 0)).toNat < q →
      let y := ((robustB2AQ n k q).toGadget (regInterp (wordInterp k))).output x ρ 0
      ResidueShares q y ∧ (∑ j, (y j).toNat) % q = (xorSum (x 0)).toNat) ↔
      n ≤ 1 ∨ k = 0 ∨ q ∣ 2^k := by
  by_cases hk : k = 0
  · subst k
    have e (x : BitVec 0) : x.toNat = 0 := by have h := x.isLt; simp at h; exact h
    simp [ResidueShares,e,hq]
  by_cases hf : q ≤ 2^k
  · rw [robustB2AQ_correct_iff n k q hq hf]
    simp [hk]
  have he := Nat.lt_of_not_ge hf
  constructor
  · intro hc
    by_cases hn : n ≤ 1
    · exact Or.inl hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    exfalso
    apply hf
    apply RegReverse.fit (n := m) (by omega)
    intro x r hx
    rw [← Nat.cast_sum,← (hc x r hx).2,ZMod.natCast_mod]
  · rintro (hn|e|hd) x r hx
    · interval_cases n
      · simp [ResidueShares]
      · let s := (splitTape (robustRecB2A 1 k).randCount 0 r).1
        have u : ∑ j, ((robustRecB2A 1 k).toGadget (regInterp (wordInterp k))).output x s 0 j =
            xorSum (x 0) := robustRecB2A_implements 1 k x s 0
        rw [Fin.sum_univ_one] at u
        unfold s at u
        simp only [ResidueShares, Fin.forall_fin_one, Fin.sum_univ_one, robustB2AQ_output,
          RegReverse.wide he, u, Nat.mod_eq_of_lt hx, hx, and_self]
    · contradiction
    exact robustB2AQ_correct _ _ _ hd x r 0 hx

end Masking.PINIModQ
