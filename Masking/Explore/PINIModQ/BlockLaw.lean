/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Parity

/-!
# Joint translations of blocks of Boolean outputs

Use disjoint blocks of n minus t positions. Changing an input in one
block preserves all outputs outside that block under a tape permutation.
Correctness determines the change of the XOR in the block. Four changes
return to the zero input and translate just one of the observed blocks.
-/

@[expose] public section

namespace Masking.PINIModQ.BlockLaw
open BCZ PINILimits

variable {n k q t m d : ℕ} {R W : Type*} [Fintype R]

/-- Translating one coordinate by this word preserves the counts. -/
def Shift (f : R → Words m d) (i : Fin m) (v : BitVec d) : Prop :=
  ∀ u, count f u = count f (Function.update u i (u i ^^^ v))

private theorem of_perm {f : R → Words m d} {i : Fin m} {v : BitVec d}
    (e : Equiv.Perm R) (h : ∀ r j, f (e r) j = f r j ^^^ (if j = i then v else 0)) :
    Shift f i v := by
  intro u
  apply Finset.card_equiv e
  intro r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  apply forall_congr'
  intro j
  rw [h]
  by_cases hj : j = i
  · subst j
    simp
  simp [hj]

private def part (E : Fin (m+1) × Fin (n-t) ↪ Fin n) (i : Fin (m+1)) :=
  Finset.univ.image fun a => E (i,a)

private def readPart (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W)
    (E : Fin (m+1) × Fin (n-t) ↪ Fin n) (x : Words n k) (r : R) (i : Fin (m+1)) : BitVec k :=
  Finset.sum (M := XorWord k) (part E i) (G.output (fun _ => x) r 0)

private def val (q : ℕ) (x : Words n k) : BitVec k :=
  BitVec.ofNat k ((∑ j, (x j).toNat) % q)

private theorem move [DecidableEq W] {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hc : CorrectA2BQ q G) (hs : IsPINI G t)
    (E : Fin (m+1) × Fin (n-t) ↪ Fin n) (i : Fin (m+1))
    {x y : Words n k} (hx : ResidueShares q x) (hy : ResidueShares q y)
    (hxy : ∀ j ∉ part E i, x j = y j) :
    ∃ e : Equiv.Perm R, ∀ r j, readPart G E y (e r) j = readPart G E x r j ^^^
      (if j = i then val q x ^^^ val q y else 0#k) := by
  classical
  have bound : (part E i)ᶜ.card ≤ t := by
    have h : Function.Injective (fun a => E (i,a)) := fun a b hab =>
      congrArg Prod.snd (E.injective hab)
    rw [Finset.card_compl, Fintype.card_fin, part, Finset.card_image_of_injective _ h,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := (simulatable_outputs_of_isPINI hs _ bound (fun _ => x) (fun _ => y)
    fun _ j hj => hxy j (Finset.mem_compl.mp hj)).exists_equiv
  refine ⟨e, fun r j => ?_⟩
  have eq (S : Finset (Fin n)) (h : S ⊆ (part E i)ᶜ) :
      Finset.sum (M := XorWord k) S (G.output (fun _ => y) (e r) 0) =
      Finset.sum (M := XorWord k) S (G.output (fun _ => x) r 0) :=
    Finset.sum_congr rfl fun l hl => congrFun (he r) (0,⟨l,h hl⟩)
  by_cases hj : j = i
  · subst j
    have total (z : Words n k) (hz : ResidueShares q z) (s : R) :
        val q z = BitVec.xor (readPart G E z s i)
          (Finset.sum (M := XorWord k) (part E i)ᶜ (G.output (fun _ => z) s 0)) := by
      unfold val
      rw [← hc (fun _ => z) s hz, BitVec.ofNat_toNat, BitVec.setWidth_eq, xorSum_eq_sum]
      let f : Fin n → XorWord k := G.output (fun _ => z) s 0
      exact (Finset.sum_add_sum_compl (part E i) f).symm
    rw [ite_eq_left rfl, total x hx r, total y hy (e r), eq _ (Finset.Subset.refl _)]
    have cancel (a b c : BitVec k) : a = b ^^^ ((b ^^^ c) ^^^ (a ^^^ c)) := by
      rw [← BitVec.xor_assoc b (b ^^^ c), ← BitVec.xor_assoc b b, BitVec.xor_self, BitVec.zero_xor,
        BitVec.xor_comm a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    exact cancel _ _ _
  simp only [hj, ite_false, BitVec.xor_zero]
  refine eq (part E j) ?_
  intro l hl
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp h
  exact hj (congrArg Prod.fst (E.injective hb.symm))

private def pair (k : ℕ) (p z : Fin n) (a b : ℕ) : Words n k :=
  fun j => BitVec.ofNat k ((if p = j then a else 0) + (if z = j then b else 0))

private theorem law {p z : Fin n} (hp : p ≠ z)
    {a b : ℕ} (ha : a < q) (hb : b < q) (hk : q ≤ 2^k) :
    ResidueShares q (pair k p z a b) ∧
    val q (pair k p z a b) = BitVec.ofNat k ((a+b)%q) := by
  have lt (j : Fin n) : (if p = j then a else 0) + (if z = j then b else 0) < q := by
    split <;> split <;> omega
  have get (j : Fin n) : (pair k p z a b j).toNat =
      (if p = j then a else 0) + (if z = j then b else 0) :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ((lt j).trans_le hk))
  refine ⟨fun j => by rw [get]; exact lt j, ?_⟩
  simp [val,get,Finset.sum_add_distrib]

/-- A function admits each second difference of the residue sum as an
independent translation in every coordinate. The proof uses the low
bits of the block XORs on the zero input. -/
theorem shifts [DecidableEq W] {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (ht : t < n) (hm : (m+1)*(n-t) ≤ n) (hk : q ≤ 2^k)
    (hc : CorrectA2BQ q G) (hs : IsPINI G t) (d : ℕ) (hd : d ≤ k) :
    ∃ f : R → Words m d, ∀ i a b, a < q → b < q →
      Shift f i (BitVec.ofNat d a ^^^ BitVec.ofNat d b ^^^ BitVec.ofNat d ((a+b)%q)) := by
  obtain ⟨E⟩ : Nonempty (Fin (m+1) × Fin (n-t) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let u : Fin (n-t) := ⟨0,by omega⟩
  let port (i : Fin (m+1)) := E (i,u)
  have mem (i) : port i ∈ part E i := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun r j => (readPart G E (fun _ => 0) r j.succ).setWidth d, ?_⟩
  intro i a b ha hb
  have neq : port i.succ ≠ port 0 := fun he =>
    (Fin.succ_ne_zero i) (congrArg Prod.fst (E.injective he))
  let X := pair k (port i.succ) (port 0)
  have hq : 0 < q := by omega
  obtain ⟨h00,e00⟩ := law neq hq hq hk
  obtain ⟨ha0,ea0⟩ := law neq ha hq hk
  obtain ⟨hab,eab⟩ := law neq ha hb hk
  obtain ⟨h0b,e0b⟩ := law neq hq hb hk
  have left (a a' b : ℕ) (j) (hj : j ∉ part E i.succ) : X a b j = X a' b j := by
    simp [X,pair,show port i.succ ≠ j from fun e => hj (e ▸ mem _)]
  have right (a b b' : ℕ) (j) (hj : j ∉ part E 0) : X a b j = X a b' j := by
    simp [X,pair,show port 0 ≠ j from fun e => hj (e ▸ mem _)]
  obtain ⟨s,h1⟩ := move hc hs E i.succ h00 ha0 (left _ _ _)
  obtain ⟨v,h2⟩ := move hc hs E 0 ha0 hab (right _ _ _)
  obtain ⟨w,h3⟩ := move hc hs E i.succ hab h0b (left _ _ _)
  obtain ⟨z,h4⟩ := move hc hs E 0 h0b h00 (right _ _ _)
  have zero : (fun _ => (0 : BitVec k)) = X 0 0 := by funext j; simp [X,pair]
  have low (x : ℕ) : (BitVec.ofNat k x).setWidth d = BitVec.ofNat d x := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd)]
  apply of_perm (((s.trans v).trans w).trans z)
  intro r j
  rw [zero]
  simp only [Equiv.trans_apply,X,h4,h3,h2,h1,Fin.succ_ne_zero,ite_false,BitVec.xor_zero,
    Fin.succ_inj,e00,ea0,eab,e0b,Nat.add_zero,Nat.zero_add,Nat.zero_mod,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : j = i
  · simp [h,BitVec.setWidth_xor,low,BitVec.xor_assoc,BitVec.xor_comm (BitVec.ofNat d ((a+b)%q))]
  simp [h]

end Masking.PINIModQ.BlockLaw
