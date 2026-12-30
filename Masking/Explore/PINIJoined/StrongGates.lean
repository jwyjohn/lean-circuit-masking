/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.GateCandidates
public import Masking.Explore.A2BCostAlt.Table

/-!
# Gate minima for first-order SNI

At one bit the encodings coincide. An output which changes with one
share must also read a random word. With at most one gate both shares
would have to reach the same gate along with a random port.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits Cslib.Circuits

variable {k : ℕ}

/-- Admissibility for two-share order-one SNI A2B. -/
abbrev IsSNIA2B (c : A2BCircuit k) :=
  IsSNIImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) 1 c

/-- Admissibility for two-share order-one SNI B2A. -/
abbrev IsSNIB2A (c : A2BCircuit k) :=
  IsSNIImpl (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1 c

/-- Minimum number of word gates for two-share order-one SNI A2B. -/
noncomputable def sniA2BGateComplexity (k : ℕ) : ℕ∞ :=
  minCost (IsSNIA2B (k := k)) (·.size)

/-- Minimum number of word gates for two-share order-one SNI B2A. -/
noncomputable def sniB2AGateComplexity (k : ℕ) : ℕ∞ :=
  minCost (IsSNIB2A (k := k)) (·.size)

private theorem of_least {P : A2BCircuit k → Prop} {g : ℕ}
    (h : IsLeast {j | ∃ c, P c ∧ c.size = j} g) :
    minCost P (·.size) = g := by
  obtain ⟨c,hc,rfl⟩ := h.1
  exact le_antisymm (minCost_le hc) (le_minCost_iff.mpr fun d hd =>
    ENat.natCast_le_natCast.mpr (h.2 ⟨d,hd,rfl⟩))

/-- Both order-one SNI minima at two bits equal four gates. -/
theorem sni_gate_minima_two :
    sniA2BGateComplexity 2 = 4 ∧ sniB2AGateComplexity 2 = 4 := by
  refine ⟨of_least (P := IsSNIA2B) (g := 4) ?_, of_least (P := IsSNIB2A) (g := 4) ?_⟩
  · simpa only [IsSNIA2B, IsSNIImpl, and_assoc] using isLeast_size_isSNI_a2b_two
  · simpa only [IsSNIB2A, IsSNIImpl, and_assoc] using isLeast_size_isSNI_b2a_two

private theorem small_eq (hk : k ≤ 1) : xorEncoding 2 k = addEncoding 2 (BitVec k) := by
  apply congrArg Encoding.mk
  funext s
  rw [xorSum_two, Fin.sum_univ_two, xor_eq_add_of_le_one hk]

private theorem zero_valid : IsSNIA2B (a2bWires 0) ∧ IsSNIB2A (a2bWires 0) := by
  have h := (gate_minima_small (show 0 ≤ 1 by decide)).2.2
  have hs : IsSNI ((a2bWires 0).toGadget (wordInterp 0)) 1 :=
    (fastIsSNI_iff _ 1).mp (by decide)
  exact ⟨⟨h.1.1,h.1.2.1,hs⟩, ⟨h.2.1.1,h.2.1.2.1,hs⟩⟩

private theorem one_support {c : A2BCircuit 1} (hc : IsSNIA2B c) (j : Fin 2) :
    ∃ a : Fin c.size,
      let S := (c.program.wireSupport (.gate a)).image c.src
      Sum.inl (0,j) ∈ S ∧ ∃ r, Sum.inr r ∈ S := by
  let x : Fin 1 → Fin 2 → BitVec 1 := fun _ i => if i = j then 1 else 0
  let G := c.toGadget (wordInterp 1)
  have delta : G.output 0 0 0 ≠ G.output x 0 0 := by
    intro h
    have e := congrArg (xorEncoding 2 1).decode h
    unfold G at e
    rw [hc.2.1, hc.2.1] at e
    fin_cases j <;> simp [addEncoding, Fin.sum_univ_two, x] at e
  obtain ⟨l,hl⟩ := Function.ne_iff.mp delta
  obtain ⟨w,ew⟩ := Option.isSome_iff_exists.mp (hc.1 0 l)
  have hs := ((isSNI_one_iff_wire _).mp hc.2.2).2 0 l
  obtain ⟨e,he⟩ := (hs 0 x (by simp [AgreeOn])).exists_equiv
  simp only [G, Gadget.output_apply, MaskedCircuit.toGadget_out, ew] at hl he
  let S := (c.program.wireSupport w).image c.src
  have hi : Sum.inl (0,j) ∈ S := by
    by_contra h
    apply hl
    apply c.program.trace_congr
    intro i hmem
    have hi := Finset.mem_image_of_mem c.src hmem
    unfold MaskedCircuit.inputVec
    cases hsrc : c.src i with
    | inr => rfl
    | inl p =>
      have hp : p.2 ≠ j := by
        intro ep
        apply h
        rwa [hsrc, show p = (0,j) from Prod.ext (Subsingleton.elim _ _) ep] at hi
      simp [x,hp]
  have hr : ∃ r, Sum.inr r ∈ S := by
    by_contra! h
    apply hl
    refine (he 0).symm.trans ?_
    apply c.program.trace_congr
    intro i hmem
    have hi := Finset.mem_image_of_mem c.src hmem
    unfold MaskedCircuit.inputVec
    cases hsrc : c.src i with
    | inl => rfl
    | inr r => exact (h r (hsrc ▸ hi)).elim
  cases w with
  | gate a => exact ⟨a,hi,hr⟩
  | input i =>
    obtain ⟨r,hr⟩ := hr
    simp [S] at hi hr
    exact (Sum.inl_ne_inr (hi.trans hr.symm)).elim

/-- Two gates are necessary for SNI even when the two encodings coincide at one bit. -/
theorem sni_gate_minima_one :
    sniA2BGateComplexity 1 = 2 ∧ sniB2AGateComplexity 1 = 2 := by
  have h : IsLeast {g | ∃ c : A2BCircuit 1, IsSNIA2B c ∧ c.size = g} 2 := by
    refine ⟨⟨addRefreshTwo 1, ?_,rfl⟩, ?_⟩
    · unfold IsSNIA2B
      rw [small_eq le_rfl]
      exact ⟨addRefreshTwo_wellFormed 1,addRefreshTwo_implements 1,addRefreshTwo_isSNI 1⟩
    rintro _ ⟨c,hc,rfl⟩
    by_contra! h
    obtain ⟨a,ha, r,hr⟩ := one_support hc 0
    obtain ⟨b,hb,_⟩ := one_support hc 1
    have e : b = a := Fin.ext (by omega)
    subst b
    let S := (c.program.wireSupport (.gate a)).image c.src
    have u : ({.inl (0,0), .inl (0,1), .inr r} : Finset _) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hr
    have t := (Finset.card_le_card u).trans
      (Finset.card_image_le.trans (A2BCostAlt.support_card _ _))
    simp at t
    omega
  have eq : sniA2BGateComplexity 1 = sniB2AGateComplexity 1 := by
    unfold sniA2BGateComplexity sniB2AGateComplexity IsSNIA2B IsSNIB2A
    rw [small_eq le_rfl]
  exact ⟨of_least h, eq.symm.trans (of_least h)⟩

/-- Prepending a two-gate arithmetic refresh transfers any probing upper bound to SNI. -/
theorem sniA2B_le_refresh {c : A2BCircuit k} (h : IsSecureA2B c) :
    sniA2BGateComplexity k ≤ ↑(c.size + 2 : ℕ) := by
  have hs : IsSNIA2B (seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k)) :=
    ⟨seqCircuit_wellFormed _ _ _ h.1,
      seqCircuit_implements (wordInterp k) h.2.1 (addRefreshTwo_implements k),
      refresh_secure_a2b_isSNI h⟩
  rw [Nat.add_comm]
  exact minCost_le (cost := fun d : A2BCircuit k => d.size) hs

/-- The shared-product circuit with a two-gate input refresh supplies
a complete PINI cell at every order, including the two small widths. -/
theorem refreshed_reuse_cell (k : ℕ) :
    PINIMixed.Conv.Valid
      (seqCircuit (A2BCostAlt.reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k))
      PINIMixed.Conv.IsA2B (2 + if k ≤ 1 then 0 else A2BCostAlt.Reuse.gates k)
      (if k ≤ 1 then 1 else 2) := by
  have h := Joined.isSecureA2B_reuse k
  refine ⟨seqCircuit_wellFormed _ _ _ h.1,
    seqCircuit_complete _ _ _ (MaskedCircuit.complete_build _ _ _ _ _ _),
    seqCircuit_implements (wordInterp k) h.2.1 (addRefreshTwo_implements k),
    (refresh_secure_a2b_isSNI h).isPINI_each_order,?_,?_⟩
  · rw [PINIMixed.Conv.ofCircuit_gates,seqCircuit_size,(A2BCostAlt.reuse_spec k).2.2.1]
    rfl
  · rw [PINIMixed.Conv.ofCircuit_rands,seqCircuit_randCount,(A2BCostAlt.reuse_spec k).2.1]
    split <;> rfl

/-- SNI has the same lower bounds as PINI and a two-gate refresh suffices for A2B. -/
theorem sni_gate_intervals (hk : 3 ≤ k) :
    5 ≤ sniA2BGateComplexity k ∧ sniA2BGateComplexity k ≤ ↑(gateUpper true k) ∧
    5 ≤ sniB2AGateComplexity k ∧ sniB2AGateComplexity k ≤ 7 := by
  refine ⟨(five_le_piniA2BGateComplexity hk).trans ?_, ?_,
    (five_le_piniB2AGateComplexity hk).trans ?_, ?_⟩
  · exact minCost_mono fun _ h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩
  · by_cases e : k = 3
    · subst k
      obtain ⟨hw,hc,hp⟩ := fifteen_isPINIA2B
      exact sniA2B_le_refresh (c := fifteen)
        ⟨hw,hc,hp.isNI.isProbingSecure (addEncoding_isPrivate 1 _)⟩
    have h := sniA2B_le_refresh (Joined.isSecureA2B_reuse k)
    rw [(A2BCostAlt.reuse_spec k).2.2.1, ite_eq_right (by omega)] at h
    simpa only [gateUpper, ite_eq_right e] using h
  · exact minCost_mono fun _ h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩
  · have h : IsSNIB2A (goubinB2AOneRand k) :=
      ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k),
        goubinB2AOneRand_implements k,goubinB2AOneRand_isSNI k⟩
    have e := minCost_le (cost := fun c : A2BCircuit k => c.size) h
    rw [goubinB2AOneRand_size] at e
    exact e

/-- Minimum random word count in a specified two-share comparison class. -/
def LeastWords (P : A2BCircuit k → Prop) (r : ℕ) : Prop :=
  IsLeast {w | ∃ c, P c ∧ c.randCount = w} r

/-- All four word minima. SNI requires one word already at width one. -/
theorem word_minima (k : ℕ) :
    LeastWords (IsPINIA2B (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsPINIB2A (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIA2B (k := k)) (if 1 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIB2A (k := k)) (if 1 ≤ k then 1 else 0) := by
  refine and_assoc.mp ⟨?_,?_⟩
  · split
    next hk => exact ⟨isLeast_randCount_isPINIA2B hk, isLeast_randCount_isPINIB2A hk⟩
    next hk =>
      obtain ⟨a,b,h⟩ := (gate_minima_small (k := k) (by omega)).2.2
      exact ⟨⟨⟨_,a,h⟩,fun _ _ => Nat.zero_le _⟩, ⟨⟨_,b,h⟩,fun _ _ => Nat.zero_le _⟩⟩
  split
  next hk =>
    refine ⟨⟨⟨goubinA2BOneRand k, ⟨(isPINIA2B_goubinA2BOneRand k).1,
      goubinA2BOneRand_implements k,goubinA2BOneRand_isSNI k⟩,rfl⟩,?_⟩,
      ⟨⟨goubinB2AOneRand k, ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
        (goubinB2AOneRand_buildOk k),goubinB2AOneRand_implements k,
        goubinB2AOneRand_isSNI k⟩,rfl⟩,?_⟩⟩
    · rintro _ ⟨c,h,rfl⟩
      exact MixedPINI.le_randCount_of_isSNI_a2b hk c h.2.1 h.2.2
    · rintro _ ⟨c,h,rfl⟩
      exact MixedPINI.le_randCount_of_isSNI_b2a hk c h.2.1 h.2.2
  next hk =>
    rw [show k = 0 by omega]
    exact ⟨⟨⟨_,zero_valid.1,rfl⟩,fun _ _ => Nat.zero_le _⟩,
      ⟨⟨_,zero_valid.2,rfl⟩,fun _ _ => Nat.zero_le _⟩⟩

/-- Gate intervals and exact random word minima for the four two-share
order-one classes. In each pair the A2B value comes first. -/
theorem two_share_costs (k : ℕ) :
    (if k ≤ 2 then
      piniA2BGateComplexity k = (if k = 2 then 4 else 0) ∧
      piniB2AGateComplexity k = (if k = 2 then 4 else 0) ∧
      sniA2BGateComplexity k = ↑(2*k) ∧ sniB2AGateComplexity k = ↑(2*k)
    else
      (5 ≤ piniA2BGateComplexity k ∧ piniA2BGateComplexity k ≤ ↑(gateUpper false k) ∧
       5 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7) ∧
      (5 ≤ sniA2BGateComplexity k ∧ sniA2BGateComplexity k ≤ ↑(gateUpper true k) ∧
       5 ≤ sniB2AGateComplexity k ∧ sniB2AGateComplexity k ≤ 7)) ∧
    LeastWords (IsPINIA2B (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsPINIB2A (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIA2B (k := k)) (if 1 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIB2A (k := k)) (if 1 ≤ k then 1 else 0) := by
  refine ⟨?_, word_minima k⟩
  split
  next hk =>
    rcases show k = 2 ∨ k = 1 ∨ k = 0 by omega with rfl | rfl | rfl
    · exact ⟨piniA2BGateComplexity_two, piniB2AGateComplexity_two, sni_gate_minima_two⟩
    · have h := gate_minima_small (k := 1) le_rfl
      exact ⟨h.1,h.2.1,sni_gate_minima_one⟩
    have h := gate_minima_small (show 0 ≤ 1 by decide)
    refine ⟨h.1,h.2.1,le_antisymm ?_ bot_le,le_antisymm ?_ bot_le⟩
    · exact minCost_le (cost := fun c : A2BCircuit 0 => c.size) zero_valid.1
    · exact minCost_le (cost := fun c : A2BCircuit 0 => c.size) zero_valid.2
  next hk => exact ⟨gate_intervals_five_joined (by omega), sni_gate_intervals (by omega)⟩

end Masking.PINIJoined
