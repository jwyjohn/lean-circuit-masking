/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.NonInterference
public import Masking.Explore.RandomFreeB2AAlt.Word
public import Masking.Security.MixedPINI.OneRand
public import Masking.Security.MixedPINI.Randomness
public import Masking.Explore.New.Randomness
public import Masking.Gadgets.KoggeStone.A2B
public import Masking.Explore.A2BCostAlt.SerialProof
public import Masking.LowerBounds.AndCount.Conversion
public import Masking.Gadgets.Coron17.Uniform
public import Masking.LowerBounds.Refresh.Uniformity

/-!
# Cost and output laws for conversions

The NI lower bound and a one-word SNI converter give both minima.
The bit cost of a word converter here specifies both output shares.
It imposes no security condition on the internal wires of the bit circuit.
Output simulation gives a uniform sharing when the selected output secret
ranges over the alphabet. This includes full-order SNI gadgets.
-/

@[expose] public section

namespace Masking.Joined

open Cslib.Circuits

/-- With two shares and width at least two, both NI and SNI require exactly
one fresh word at order one. -/
theorem b2a_randCount_minima (k : ℕ) (hk : 2 ≤ k) :
    niComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1 ∧
    sniComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1 := by
  have lo := RandomFreeB2A.one_le_niComplexity_randCount (wordInterp k) hk
  have mid := niComplexity_le_sniComplexity (wordInterp k) (xorEncoding 2 k)
    (addEncoding 2 (BitVec k)) (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k)
    MaskedCircuit.randCount 1
  have h : IsSNIImpl (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      id 1 (goubinB2AOneRand k) :=
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k),
      goubinB2AOneRand_implements k, goubinB2AOneRand_isSNI k⟩
  have hi := sniComplexity_le _ _ _ _ MaskedCircuit.randCount h
  rw [goubinB2AOneRand_randCount, Nat.cast_one] at hi
  exact ⟨le_antisymm (mid.trans hi) lo, le_antisymm hi (lo.trans mid)⟩

section BitCost

variable {k : ℕ}

/-- A well-formed bit circuit that agrees with both output words for every
input sharing and all choices of the coins of the two circuits. -/
def MatchesShares (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (b : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2) : Prop :=
  b.WellFormed ∧ ∀ x r ρ, (b.toGadget boolInterp).packWords.output x r 0 =
    (c.toGadget (wordInterp k)).output x ρ 0

/-- Each bit implementation of a correct two-share word conversion needs
at least one AND per carry below the top bit. -/
theorem le_andCount_of_matchesShares
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2}
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) id)
    {b : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2}
    (hb : MatchesShares c b) : k - 1 ≤ b.andCount := by
  apply le_andCount_of_a2b le_rfl b
  intro x r i
  rw [Subsingleton.elim i 0, hb.2 x r (fun _ => 0)]
  exact hc x (fun _ => 0) 0

private def addAndMask (k : ℕ) (z : Fin (k + k) → Bool) : Fin (k + k) → Bool :=
  Fin.addCases (fun j => addBits k z j ^^ z (Fin.natAdd k j)) fun j => z (Fin.natAdd k j)

private theorem exists_addAndMask (k : ℕ) :
    ∃ C : Circuit boolSignature (k + k) (k + k),
      andGates C.program = k - 1 ∧ C.Computes boolInterp (addAndMask k) := by
  obtain ⟨C, hC, hF⟩ := exists_circuit_addBits k
  have h : HasAndProgram (k - 1) (available boolInterp C.program) :=
    ⟨_, C.program, hC, Set.Subset.rfl⟩
  have second (j : Fin k) : (fun z => z (Fin.natAdd k j)) ∈ available boolInterp C.program :=
    inputs_subset_available _ ⟨_, rfl⟩
  let L (j : Fin k) : List ((Fin (k + k) → Bool) → Bool) :=
    [fun z => addBits k z j, fun z => z (Fin.natAdd k j)]
  refine (h.xorFamily L ?_).exists_circuit _ ?_
  · intro j f hf
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact mem_available.mpr ⟨C.outputs j, fun z => congrFun (hF z) j⟩
    · exact second j
  · intro i
    induction i using Fin.addCases with
    | left j =>
      refine Set.mem_union_right _ ⟨j, ?_⟩
      funext z
      simp [L, addAndMask]
    | right j =>
      simp only [addAndMask, Fin.addCases_right]
      exact Set.mem_union_left _ (second j)

private theorem exists_bitSharing (k : ℕ) :
    ∃ b : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2,
      b.WellFormed ∧ b.andCount = k - 1 ∧
      ∀ x r, (b.toGadget boolInterp).packWords.output x r 0 =
        ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  obtain ⟨C, hC, hF⟩ := exists_addAndMask k
  let feed : Fin (k + k) → List ((Fin 1 × Fin k) × Fin 2) :=
    Fin.addCases (fun b => [((0, b), 0)]) fun b => [((0, b), 1)]
  let outs (p : Fin 1 × Fin k) (j : Fin 2) :=
    some (if j = 0 then Fin.castAdd k p.2 else Fin.natAdd k p.2)
  obtain ⟨b, hw, _, _, ha, ho⟩ := exists_maskedCircuit C feed outs
  refine ⟨b, hw, ha.trans hC, fun x r => ?_⟩
  let z (i : Fin (k + k)) : Bool :=
    ((feed i).map fun p => bitShares x p.1 p.2).foldr Bool.xor false
  have hz₀ : (BitVec.ofFnLE fun j => z (Fin.castAdd k j)) = x 0 0 := by
    ext i hi
    simp [z, feed, bitShares]
  have hz₁ (j : Fin k) : z (Fin.natAdd k j) = (x 0 1)[j] := by
    simp only [z, feed, Fin.addCases_right, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Bool.xor_false]
    rfl
  have hz : (BitVec.ofFnLE fun j => z (Fin.natAdd k j)) = x 0 1 := by
    ext i hi
    rw [BitVec.getElem_ofFnLE, hz₁]
    rfl
  rw [Gadget.output_packWords]
  funext j
  ext i hi
  rw [getElem_wordShares, ho]
  change C.eval boolInterp z (if j = 0 then Fin.castAdd k ⟨i, hi⟩ else Fin.natAdd k ⟨i, hi⟩) = _
  rw [hF z]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, addAndMask, Fin.addCases_left, addBits, hz₀, hz, hz₁]
    exact (BitVec.getElem_xor hi).symm
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), addAndMask, Fin.addCases_right, hz₁]
    rfl

/-- The bound is sharp for every correct converter that keeps the second share. -/
theorem minCost_of_keepsSecond
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2}
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) id)
    (keep : ∀ x ρ, (c.toGadget (wordInterp k)).output x ρ 0 1 = x 0 1) :
    minCost (MatchesShares c) MaskedCircuit.andCount = (k - 1 : ℕ) := by
  apply le_antisymm
  · obtain ⟨b, hw, ha, ho⟩ := exists_bitSharing k
    rw [← ha]
    refine minCost_le (a := b) ⟨hw, fun x r ρ => ?_⟩
    rw [ho]
    have he := hc x ρ 0
    simp only [id, addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, keep] at he
    funext j
    fin_cases j
    · simp [← he, BitVec.xor_assoc]
    · exact (keep x ρ).symm
  · exact le_minCost_iff.mpr fun _ hb => by exact_mod_cast le_andCount_of_matchesShares hc hb

/-- Minimum bit AND count for the two output shares of the prefix converter. -/
theorem ksA2B_bitCost (k : ℕ) :
    minCost (MatchesShares (ksA2B k)) MaskedCircuit.andCount = (k - 1 : ℕ) :=
  minCost_of_keepsSecond (ksA2B_implements k) fun x ρ => congrFun (ksA2B_output k x ρ) 1

open A2BCostAlt

/-- Minimum bit AND count for the two output shares of the fast converter. -/
theorem fast_bitCost (k : ℕ) :
    minCost (MatchesShares (fast k)) MaskedCircuit.andCount = (k - 1 : ℕ) := by
  apply minCost_of_keepsSecond (fast_spec k).1.2.1
  by_cases h : k ≤ 1
  · rw [fast, ite_eq_left h]
    intro x ρ
    rfl
  · rw [fast, ite_eq_right h]
    exact fun x ρ => congrFun (output k (exponent k) (rounds k (exponent k)) x ρ) 1

/-- Minimum bit AND count for the two output shares of the converter with shared products. -/
theorem reuse_bitCost (k : ℕ) :
    minCost (MatchesShares (reuse k)) MaskedCircuit.andCount = (k - 1 : ℕ) := by
  apply minCost_of_keepsSecond (reuse_spec k).1.2.1
  by_cases h : k ≤ 1
  · rw [reuse, ite_eq_left h]
    intro x ρ
    rfl
  · rw [reuse, ite_eq_right h]
    intro x ρ
    let e := Reuse.exponent k
    exact congrFun ((Reuse.output k e (rounds k e) x ρ).trans (output k e (rounds k e) x ρ)) 1

/-- An upper bound on the number of whole-word AND operations in each program. -/
theorem wordAnd_upper (k : ℕ) (hk : 4 ≤ k) :
    (ksA2B k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1) ∧
    (fast k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1) ∧
    (reuse k).countOps (fun op => decide (op = WordOp.and)) ≤ 8 * (k - 1) := by
  have hr : ksRounds k ≤ k - 1 :=
    max_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) (by omega)
  have hf : (fast k).size ≤ 8 * (k - 1) := by
    rw [(fast_spec k).2.2.1, ite_eq_right (by omega : ¬ k ≤ 1)]
    have := linear k (by omega)
    omega
  refine ⟨?_, ((fast k).countOps_le_size _).trans hf,
    ((reuse k).countOps_le_size _).trans ((reuse_spec k).2.2.2.2.trans hf)⟩
  rw [ksA2B_andGateCount]
  omega

/-- The bit lower bound fails for whole-word AND operations at width 64. -/
theorem ksA2B_wordAnd_lt_bitBound :
    (ksA2B 64).countOps (fun op => decide (op = WordOp.and)) = 46 ∧ 46 < 64 - 1 := by
  rw [ksA2B_andGateCount]
  decide

end BitCost

section Uniformity

variable {ι κ V R W : Type*} {m n : ℕ}

/-- The two formulations of cancellation differ only in the order of the arguments. -/
theorem fixesShare_iff_cancellative (F : Encoding n V) :
    MixedPINI.FixesShare F ↔ F.IsCancellative :=
  ⟨fun h y z j he hd => h j y z hd he, fun h j y z hd he => h y z j he hd⟩

/-- Over a finite alphabet, cancellation is equivalent to bijectivity in each share. -/
theorem cancellative_iff_shareBijective [Finite V] (F : Encoding n V) :
    F.IsCancellative ↔ F.IsShareBijective := by
  constructor
  · intro h j x
    apply Finite.injective_iff_bijective.mp
    intro a b he
    have e := h (Function.update x j a) (Function.update x j b) j
      (fun i hi => by simp [hi]) he
    simpa using congrFun e j
  · exact fun h _ _ j => h.eq_of_agree j

variable [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]
  {G : Gadget ι κ m n V R W} {E : Encoding m V} {F : Encoding n V}
  {f : (ι → V) → κ → V}

/-- Simulating every set of at most `n - 1` outputs suffices for uniformity
at a port whose secret attains every value on actual input sharings. -/
theorem uniform_of_outputsSimulatable (h : OutputsSimulatable G (n - 1))
    (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    IsUniform fun r =>
      (⟨G.output x r o, hc x r o⟩ : F.Sharing (f (fun i => E.decode (x i)) o)) := by
  cases isEmpty_or_nonempty R with
  | inl hR => intro v; simp [count]
  | inr hR =>
    let Y (z : ι → Fin m → V) (r : R) : F.Sharing (f (fun i => E.decode (z i)) o) :=
      ⟨G.output z r o, hc z r o⟩
    exact uniformSharing_of_projections (R := fun _ => R) Y hs
      (fun j => h.sameDist_restrict o (Finset.univ.erase j) (by simp)) x

/-- A correct full-order SNI gadget gives a uniform sharing at each
surjective output port, for every fixed input sharing. -/
theorem uniform_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    IsUniform fun r =>
      (⟨G.output x r o, hc x r o⟩ : F.Sharing (f (fun i => E.decode (x i)) o)) :=
  uniform_of_outputsSimulatable h.outputsSimulatable hc o hs x

/-- The distribution of the output tuple is the law of the value map on sharings. -/
theorem hasUniformOutput_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) :
    HasUniformOutput G x o F (f (fun i => E.decode (x i)) o) :=
  ((uniform_of_isSNI h hc o hs x).sameDist
    (isUniform_of_bijective Function.bijective_id)).comp Subtype.val

/-- For a cancellative encoding every proper subset of the output shares is uniform. -/
theorem uniform_restrict_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (hF : F.IsCancellative) (o : κ)
    (hs : Function.Surjective fun x : ι → Fin m → V => f (fun i => E.decode (x i)) o)
    (x : ι → Fin m → V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform fun r => T.restrict (G.output x r o) := by
  have hT' := ((cancellative_iff_shareBijective F).mp hF).isUniform_restrict
    (f (fun i => E.decode (x i)) o) T hT
  have hu := (uniform_of_isSNI h hc o hs x).comp_isUniform hT'
  exact hu

/-- Deleting one share gives the projection indexed by all other positions. -/
theorem uniform_except_of_isSNI (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (hF : MixedPINI.FixesShare F) (hE : E.IsSurjective) (o : κ)
    (hf : Function.Surjective fun s => f s o) (x : ι → Fin m → V) (j : Fin n) :
    IsUniform fun r (i : {i // i ≠ j}) => G.output x r o i.val := by
  have hs : Function.Surjective fun z : ι → Fin m → V => f (fun i => E.decode (z i)) o := by
    intro v
    obtain ⟨s, he⟩ := hf v
    choose z hz using fun i => hE (s i)
    exact ⟨z, (congrArg (fun t => f t o) (funext hz)).trans he⟩
  let T := Finset.univ.erase j
  have hu := uniform_restrict_of_isSNI h hc ((fixesShare_iff_cancellative F).mp hF) o hs x T
    (by simpa [T] using Nat.zero_lt_of_lt j.isLt)
  let e : {i // i ≠ j} ≃ ↥T := Equiv.subtypeEquivRight fun i => by simp [T]
  have hp := hu.comp_isUniform (isUniform_of_bijective
    (Equiv.arrowCongr e.symm (Equiv.refl V)).bijective)
  exact hp

/-- A full-order SNI B2A conversion gives a uniform additive sharing. -/
theorem b2a_uniform {k : ℕ}
    {C : Gadget (Fin 1) (Fin 1) (m + 1) (n + 1) (BitVec k) R W}
    (h : IsSNI C n) (hc : Implements C (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) (x : Fin 1 → Fin (m + 1) → BitVec k) :
    SameDist (fun r => C.output x r 0)
      (fun y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0)) => y.val) := by
  refine hasUniformOutput_of_isSNI (G := C) h hc 0 ?_ x
  intro v
  obtain ⟨y, hy⟩ := xorEncoding_isSurjective m k v
  exact ⟨fun _ => y, hy⟩

/-- For a Boolean refresh the entire output is uniform on the sharings of the input. -/
theorem xorRefresh_uniform {k : ℕ}
    {C : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (h : IsSNI C (n - 1))
    (hc : Implements C (xorEncoding n k) (xorEncoding n k) id)
    (x : Fin 1 → Fin n → BitVec k) :
    HasUniformOutput C x 0 (xorEncoding n k) (xorSum (x 0)) := by
  cases n with
  | zero =>
    intro w
    unfold count
    rw [Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _,
      Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _,
      Finset.card_univ, Finset.card_univ, Nat.mul_comm]
  | succ n =>
    refine hasUniformOutput_of_isSNI h hc 0 ?_ x
    intro v
    obtain ⟨y, hy⟩ := xorEncoding_isSurjective n k v
    exact ⟨fun _ => y, hy⟩

/-- A refresh over a finite share-bijective encoding makes each proper
subset of the output shares uniform. This covers XOR and additive refresh. -/
theorem refresh_uniform_restrict [Nonempty V] {C : Gadget (Fin 1) (Fin 1) n n V R W}
    (h : IsSNI C (n - 1)) (hc : Implements C F F id) (hF : F.IsShareBijective)
    (x : Fin 1 → Fin n → V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform fun r => T.restrict (C.output x r 0) := by
  cases n with
  | zero => exact absurd hT (Nat.not_lt_zero _)
  | succ n =>
    refine uniform_restrict_of_isSNI h hc ((cancellative_iff_shareBijective F).mpr hF) 0 ?_ x T hT
    intro v
    obtain ⟨y, hy⟩ := hF.isSurjective v
    exact ⟨fun _ => y, hy⟩

end Uniformity

section Programs

/-- Both conversions without fresh randomness give the same two arithmetic shares. -/
theorem randomFree_output_eq (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 0 → BitVec k) :
    ((RandomFreeB2A.wordB2A k).toGadget (wordInterp k)).output x r 0 =
      ((RandomFreeB2AAlt.wordCircuit k).toGadget (wordInterp k)).output x r 0 := by
  rw [RandomFreeB2A.wordB2A_output, RandomFreeB2AAlt.wordCircuit_output]

/-- The circuit from the reachability construction satisfies the random-free specification. -/
theorem wordCircuit_isRandomFree (k : ℕ) :
    RandomFreeB2A.IsRandomFreeB2A (RandomFreeB2AAlt.wordCircuit k) :=
  ⟨RandomFreeB2AAlt.wordCircuit_randCount k,
    MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (RandomFreeB2AAlt.wordCircuit_buildOk k),
    RandomFreeB2AAlt.wordCircuit_implements k, RandomFreeB2AAlt.wordCircuit_isProbingSecure k⟩

private def firstInputs {k n : ℕ} : Program (wordSignature k) 3 n → List (Wire 3 0)
  | .empty => []
  | @Program.gate _ _ 0 _ l => List.ofFn l.wires
  | @Program.gate _ _ (_ + 1) p _ => firstInputs p

private theorem ne_of_firstInputs {k : ℕ} (a b : Program (wordSignature k) 3 7)
    (ha : firstInputs a = [.input 0, .input 2])
    (hb : firstInputs b = [.input 1, .input 2]) : a ≠ b := by
  intro h
  have diff := congrArg firstInputs h
  rw [ha, hb] at diff
  exact (by decide : ([Wire.input 0, Wire.input 2] : List (Wire 3 0)) ≠
    [Wire.input 1, Wire.input 2]) diff

/-- The first gate of each seven-gate converter reads a different input share. -/
theorem oneRand_program_ne (k : ℕ) :
    @Ne (Program (wordSignature k) 3 7) (goubinB2AOneRand k).program (oneWordB2A k).program :=
  ne_of_firstInputs (k := k) (goubinB2AOneRand k).program (oneWordB2A k).program rfl rfl

/-- XOR with the second input share relates the coins of the two seven-gate converters. -/
theorem oneRand_output_eq (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 1 → BitVec k) :
    ((goubinB2AOneRand k).toGadget (wordInterp k)).output x r 0 =
      ((oneWordB2A k).toGadget (wordInterp k)).output x (fun _ => x 0 1 ^^^ r 0) 0 :=
  (goubinB2AOneRand_output k x r).trans (oneWordB2A_output x (fun _ => x 0 1 ^^^ r 0)).symm

end Programs

end Masking.Joined
