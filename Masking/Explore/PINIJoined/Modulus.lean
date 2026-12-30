/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Change
public import Masking.Explore.PINIModQ.RoundTrips
public import Masking.Explore.PINIModQ.RegisteredA2B
public import Masking.Explore.PINIModQ.TreeCost
public import Masking.Explore.PINIJoined.GeneralPaths
public import Masking.Gadgets.ModQ.Linear

/-!
# Addition from residue shares in the two probing models

The Boolean path converts two arithmetic inputs on independent tapes.
It returns a Boolean sharing. The arithmetic path stays in the residue
signature. Its output is an arithmetic sharing.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv PINIModQ BCZ

variable {n k q : ℕ} {R W S U : Type*}

/-- If each arithmetic share is below q, the forward conversion returns
the canonical residue on every tape. -/
def FromResidues (q : ℕ) (A : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ x r i, ResidueShares q (x 0) →
    (xorSum (A.output x r i)).toNat = (∑ j, (x 0 j).toNat) % q

/-- If each share of both arithmetic inputs is below q, the output XOR
is the canonical sum modulo q. -/
def AddsResidues (q : ℕ)
    (G : Gadget (Fin 1 ⊕ Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ x r i, ResidueShares q (x (.inl 0)) → ResidueShares q (x (.inr 0)) →
    (xorSum (G.output x r i)).toNat =
      ((∑ j, (x (.inl 0) j).toNat) + ∑ j, (x (.inr 0) j).toNat) % q

/-- The range of the forward conversions suffices for the input condition
of the Boolean adder, even when the sums of the raw shares exceed a word. -/
theorem addsResidues_of_cells (hq : 0 < q)
    {A : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    {C : Gadget (Fin 2) (Fin 1) n n (BitVec k) S U}
    (ha : FromResidues q A) (hc : CorrectSum C q) :
    AddsResidues q (C.comp ((A.par A).comapOutputs pairIdx)) := by
  intro x r i hx hy
  let y := ((A.par A).comapOutputs pairIdx).output x r.1
  have a : (xorSum (y 0)).toNat = (∑ j, (x (.inl 0) j).toNat) % q :=
    ha (fun j => x (.inl j)) r.1.1 0 hx
  have b : (xorSum (y 1)).toNat = (∑ j, (x (.inr 0) j).toNat) % q :=
    ha (fun j => x (.inr j)) r.1.2 0 hy
  have h : ResidueOperands q y := by
    intro j
    fin_cases j
    · exact a.trans_lt (Nat.mod_lt _ hq)
    · exact b.trans_lt (Nat.mod_lt _ hq)
  exact (hc y r.2 i h).trans (by rw [a,b,← Nat.add_mod])

/-- The cost of the Boolean path counts word gates. The arithmetic
path uses one native modular addition per share. -/
def ResidueCosts (n k q : ℕ) : Prop :=
  let a := recA2BQ n k q
  let c := addQ n k q
  let j := ksRounds k
  let p := n*(n-1)/2
  (modAdd n q).size = n ∧ (modAdd n q).randCount = 0 ∧
  2*a.size+c.size = 2*((28*j+8)*Direct.pairCount n+(10*j+9)*Direct.mass n+2*(n-1))+
    (28*j+6)*p+(10*j+9)*n+2 ∧
  2*a.randCount+c.randCount = 2*((6*j+2)*Direct.pairCount n)+(6*j+1)*p ∧
  (modAdd n q).size < 2*a.size+c.size ∧
  (modAdd n q).randCount < 2*a.randCount+c.randCount

/-- Exact counts for every share count and width of at least two.
The counts do not depend on the modulus. -/
theorem residue_costs (n k q : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) : ResidueCosts n k q := by
  have e (i : ℕ) : (treeAdder k 0).nodeGates i =
      (28*ksRounds k+8)*(i*(i-1)/2)+(10*ksRounds k+9)*i+2 := by
    rw [treeGates_eq,Nat.mul_left_comm (ksRounds k-1) 2]
    have h := compact_node i k
    have p := Rec.pairs i
    ring_nf at h ⊢
    omega
  have g : (recA2BQ n k q).size =
      (28*ksRounds k+8)*Direct.pairCount n+(10*ksRounds k+9)*Direct.mass n+2*(n-1) := by
    rw [(recA2BQ_cost n k q).1,recA2BQGates,Direct.tree_poly _ _ _ e]
  have w : (recA2BQ n k q).randCount = (6*ksRounds k+2)*Direct.pairCount n := by
    rw [(recA2BQ_cost n k q).2,recA2BQRand,Direct.tree_poly (6*ksRounds k+2) 0 0
      (fun i => by simp [treeWords_eq])]
    simp
  obtain ⟨gc,wc⟩ := addQ_cost n k q hn hk
  have m : (modAdd n q).randCount = 0 := rfl
  unfold ResidueCosts
  dsimp only
  refine ⟨modAdd_size n q,m,?_,?_,?_,?_⟩
  · rw [g,gc]
    have h := compact_node n k
    have p := Rec.pairs n
    ring_nf at h ⊢
    omega
  · rw [w,wc]
  · rw [modAdd_size,gc]
    omega
  · rw [m,wc]
    have h : 0 < n*(n-1)/2 := by have := Rec.pairs n; nlinarith
    positivity

/-- For a positive nondividing modulus, the forward conversion and sum
are correct for shares below q under `2*q ≤ 2^k`. The security and reverse
existence tests use the outer hypotheses alone. The reverse direction
admits a residue tape. -/
theorem word_modulus (n k q : ℕ) [NeZero q] (hw : q ≤ 2^k) (hd : ¬ q ∣ 2^k) :
    let a := (recA2BQ n k q).toGadget (wordInterp k)
    let c := (addQ n k q).toGadget (wordInterp k)
    let s := c.comp ((a.par a).comapOutputs pairIdx)
    let b := residueB2A n k q
    let m := (modAdd n q).toGadget (modInterp q)
    (∀ t, IsPINI a t ∧ IsPINI c t ∧ IsPINI s t ∧ IsPINI b t ∧ IsPINI m t) ∧
    (2*q ≤ 2^k → FromResidues q a ∧ CorrectSum c q ∧ AddsResidues q s ∧
      RoundTrips q (a.comp b) (b.comp a)) ∧
    Converts q b ∧ IsSNI b (n-1) ∧
    Implements m (addEncoding n (ZMod q)) (addEncoding n (ZMod q)) (fun x _ => x 0 + x 1) ∧
    (∀ t, (∃ z : Rec.Circuit n k, z.WellFormed ∧ z.Complete ∧
      CorrectB2AQ q (z.toGadget (wordInterp k)) ∧ IsPINI (z.toGadget (wordInterp k)) t) ↔
        n ≤ 1 ∨ t = 0) ∧
    (2 ≤ n → 2*q ≤ 2^k → ResidueCosts n k q) := by
  have hq := NeZero.pos q
  have h : 1 < q := by
    by_contra! e
    exact hd (by rw [show q = 1 by omega]; exact one_dvd _)
  have hk : 1 ≤ k := by
    by_contra! e
    rw [show k = 0 by omega,pow_zero] at hw
    omega
  refine ⟨?_,?_,residueB2A_converts n k q hk hw,residueB2A_isSNI n k q hk,
    modAdd_implements n q,?_,?_⟩
  · intro t
    have ha := recA2BQ_isPINI n k q t
    have hc := addQ_isPINI n k q t
    exact ⟨ha,hc,hc.comp ((ha.par ha).comapOutputs pairIdx),
      residueB2A_isPINI n k q t hk,modAdd_isPINI n q t⟩
  · intro w
    have ha : FromResidues q ((recA2BQ n k q).toGadget (wordInterp k)) :=
      recA2BQ_toNat n k q hq w
    have hc : CorrectSum ((addQ n k q).toGadget (wordInterp k)) q :=
      addQ_correct n k q hq w
    exact ⟨ha,hc,addsResidues_of_cells hq ha hc,(residue_roundTrips n k q w).2⟩
  · intro t
    simp only [exists_pini_b2aQ_all_iff n k q t hq hw,hd,or_false]
  · intro hn w
    apply residue_costs n k q hn
    by_contra! e
    rw [show k = 1 by omega,pow_one] at w
    omega

/-- Network cost in the explicit register model. The two forward
conversions run in parallel. The last addition follows both. -/
theorem registered_residue_costs (n k q : ℕ) :
    let a := robustA2BQ n k q
    let c := robustAddQ n k q
    let h := Nat.clog 2 n
    let u := (2^h-n)*(n*RegSum.depth k)
    let m := 2*(n-1)+1
    2*a.size+c.size = 2*(n*(n-1)+u)+m*RegSum.size n k ∧
    2*a.regCount+c.regCount = 2*u+m*RegSum.registers n k ∧
    2*a.randCount+c.randCount = m*RegSum.words n k ∧
    a.depth regCost+c.depth regCost = (if n = 0 then 0 else (h+1)*RegSum.depth k) := by
  dsimp only
  obtain ⟨g,r,w,d⟩ := robustA2BQ_cost n k q
  obtain ⟨s,t,v,e⟩ := robustAddQ_cost n k q
  rw [g,r,w,d,s,t,v,e]
  refine ⟨by ring,by ring,by ring,?_⟩
  split
  next h => simp [h]
  next => ring

/-- With `2*q ≤ 2^k`, two registered conversions followed by the adder
compute the residue sum for shares below q. Security and the three
existence tests use the outer hypotheses alone. -/
theorem registered_modulus (n k q : ℕ) (hq : 1 < q) (hw : q ≤ 2^k) :
    let a := robustA2BQ n k q
    let c := robustAddQ n k q
    let i := regInterp (wordInterp k)
    let u := ((a.toGadget i).par (a.toGadget i)).comapOutputs pairIdx
    let s := (c.toGadget i).comp u
    let e := compExt u (parExt a.glitchExt a.glitchExt) c.glitchExt c.inputSrc
    (∀ t, IsRobustPINI (a.toGadget i) a.glitchExt t ∧
      IsRobustPINI (c.toGadget i) c.glitchExt t ∧ IsRobustPINI s e t) ∧
    (CorrectSum (c.toGadget i) q ↔ n = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k) ∧
    (2*q ≤ 2^k → FromResidues q (a.toGadget i) ∧ AddsResidues q s) ∧
    (2 ≤ n → ∀ t, 1 ≤ t →
      (∀ p, 1 < p → p ≤ 2^k →
        (RegisteredChange (residueEncoding n k p) (ResidueShares p) q t ↔ q ∣ p*2^k)) ∧
      (RegisteredChange (addEncoding n (BitVec k)) (fun _ => True) q t ↔ q ∣ 2^k) ∧
      (RegisteredChange (xorEncoding n k) (fun _ => True) q t ↔ q ∣ 2^k)) := by
  have hp : 0 < q := by omega
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hw
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have a := robustA2BQ_isRobustPINI n k q t
    have c := robustAddQ_isRobustPINI n k q t
    have e := (robustA2BQ n k q).isExtension_glitchExt (regInterp (wordInterp k))
    exact ⟨a,c,c.comp ((a.par a).comapOutputs pairIdx) (Gadget.IsExtension.par e e)
      ((robustAddQ n k q).isInputMap_inputSrc _)⟩
  · simpa only [hk,false_or] using robustAddQ_width_iff n k q hp
  · intro w
    have ha : FromResidues q ((robustA2BQ n k q).toGadget (regInterp (wordInterp k))) :=
      robustA2BQ_toNat n k q hp w
    exact ⟨ha,addsResidues_of_cells hp ha (robustAddQ_correct n k q hp w)⟩
  · intro hn t ht
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨fun p h z => exists_robustPINI_change_iff l k p q t h z hq hw ht,
      exists_robustPINI_word_iff l k q t hq hw ht,
      exists_robustPINI_boolean_iff l k q t hq hw ht⟩

end Masking.PINIJoined
