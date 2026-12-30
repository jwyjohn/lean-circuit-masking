/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Extension
public import Masking.Explore.PINILimits.ShiftSeed
public import Masking.Explore.PINILimits.PortCount
public import Masking.Explore.PINIConv.PrefixDomain
public import Masking.Explore.PINIConv.RoundTape
public import Masking.Explore.PINIConv.PairParity
public import Masking.Explore.PINIConv.StrongPair
public import Masking.Explore.PINIConv.DirectOutput

/-!
# Prefix extensions for the conversion trees

For output simulation the table is constant. For a tree that preserves
low bits only one pattern occurs. In both cases the positive entries
are equal. This lets us construct an extension on the declared tape.
-/

@[expose] public section

namespace Masking.PINILimits.PrefixTape

open PINIConv TailCounts

variable {n k : ℕ} {R W : Type} [Fintype R] [Nonempty R] [DecidableEq W]
  {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}

/-- Full simulation of proper output sets makes all table entries equal. -/
theorem simulated_table (hk : 1 ≤ k)
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI G n) (ho : OutputsSimulatable G n) (b : Fin n → Bool) :
    table G b = multiplicity G 0 0 := by
  let x : Fin (n+1) → BitVec k := Fin.cons 0 (fun j => if b j then 1 else 0)
  have e : changes x 0 = b := by
    funext j
    have hk' : 0 < k := hk
    cases h : b j <;> simp [changes,x,h,par,hk']
  let S := Finset.univ.erase (0 : Fin (n+1))
  let project (f : ↥S → BitVec k) (j : Fin n) :=
    f ⟨j.succ,Finset.mem_erase.mpr ⟨j.succ_ne_zero,Finset.mem_univ _⟩⟩
  have h := (ho.sameDist_restrict 0 S (by simp [S]) (fun _ => x) 0).comp project
  rw [← e,← a2b G hk hc hp]
  exact (sameDist_iff_count_eq _ _).mp h 0

omit [Nonempty R] [DecidableEq W] in
/-- Preserving low bits at zero restricts the table to one possible pattern. -/
theorem preserved_table (hk : 1 ≤ k)
    (h : ∀ r i, par (G.output 0 r 0 i) = false) (b : Fin n → Bool)
    (hb : 0 < table G b) : b = fun _ => false := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hb
  have he := (Finset.mem_filter.mp hr).2
  funext j
  have e := congrArg par (congrFun he j)
  change par (G.output 0 r 0 j.succ) = _ at e
  rw [h] at e
  have hk' : 0 < k := hk
  cases h' : b j
  · rfl
  · simp [h',par,hk'] at e

variable (c : UnaryCircuit n k)

/-- The triangular tape bound holds with auxiliary prefix values.
The earlier prefixes need no physical wires. -/
theorem Extends.quadratic (hk : 2 ≤ k) (h : Extends (c.toGadget (wordInterp k))) :
    n*(n+1)/2 - n*(n+1)/2/k ≤ c.randCount ∧ n*(n+1) ≤ 4*c.randCount := by
  obtain ⟨Y,_,hm,hc⟩ := h
  have ht := card Y hm hc
  rw [Fintype.card_fun,card_word,Fintype.card_fin,← pow_mul,← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht
  have hle := (word_rounding (show 1 ≤ k by omega) _ _).mp ht
  have hdiv : n*(n+1)/2/k ≤ n*(n+1)/2/2 := Nat.div_le_div_left hk (by decide)
  have hpair := Rec.pairs (n+1)
  rw [Nat.add_sub_cancel,Nat.mul_comm (n+1) n,
    show (n+1)^2 = n*(n+1)+(n+1) by ring] at hpair
  omega

/-- Equal positive entries suffice with one word per pair of shares. -/
theorem extends_of_flat
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI (c.toGadget (wordInterp k)) n)
    (hr : n*(n+1)/2 ≤ c.randCount)
    (hf : ∀ a b, 0 < table (c.toGadget (wordInterp k)) a →
      0 < table (c.toGadget (wordInterp k)) b →
      table (c.toGadget (wordInterp k)) a = table (c.toGadget (wordInterp k)) b) :
    Extends (c.toGadget (wordInterp k)) := by
  apply (extends_iff hc hp).mpr
  intro b hb
  rcases Nat.eq_zero_or_pos k with h | hk
  · simp only [h,Nat.zero_sub,pow_zero,one_pow]
    exact hb
  let D := c.toGadget (wordInterp k)
  have ht := TailCounts.total D hk (evenInvariant_outputs_a2b hc hp 0)
  rw [Fintype.card_fun,card_word,Fintype.card_fin] at ht
  have bound : ∑ a, table D a ≤ 2^n * table D b := by
    calc
      _ ≤ ∑ _a : Fin n → Bool, table D b := Finset.sum_le_sum fun a _ => by
        rcases Nat.eq_zero_or_pos (table D a) with h | h
        · exact h.le.trans (Nat.zero_le _)
        exact (hf a b h hb).le
      _ = _ := by simp
  have mul : (2^(k-1))^n * 2^n = (2^k)^n := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hk]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^k)^n)
  calc
    _ ≤ (2^k)^n * (2^k)^pairsBefore n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _)
    _ ≤ (2^k)^c.randCount := by
      rw [← pow_add,← pairs_split]
      exact Nat.pow_le_pow_right (by positivity) hr
    _ ≤ _ := by
      rw [← ht,← mul,mul_assoc]
      exact Nat.mul_le_mul_left _ bound

/-- A prefix extension with at most one declared random word per gate
on average. This condition excludes arbitrarily long unused tapes. -/
def WithinSize (c : UnaryCircuit n k) : Prop :=
  Extends (c.toGadget (wordInterp k)) ∧ c.randCount ≤ c.size

/-- Quadratic gate and random word bounds for this class. -/
theorem WithinSize.bounds (hk : 2 ≤ k) (h : WithinSize c) :
    n*(n+1)/2 - n*(n+1)/2/k ≤ c.randCount ∧ n*(n+1) ≤ 4*c.size := by
  obtain ⟨a,b⟩ := h.1.quadratic c hk
  exact ⟨a,b.trans (Nat.mul_le_mul_left _ h.2)⟩

private theorem simulated
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI (c.toGadget (wordInterp k)) n)
    (ho : OutputsSimulatable (c.toGadget (wordInterp k)) n)
    (hr : n*(n+1)/2 ≤ c.randCount) : Extends (c.toGadget (wordInterp k)) := by
  apply extends_of_flat c hc hp hr
  intro a b _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact congrArg (multiplicity _ 0) (Subsingleton.elim _ _)
  exact (simulated_table hk hc hp ho a).trans (simulated_table hk hc hp ho b).symm

private theorem words (n k : ℕ) :
    n*(n+1)/2 ≤ (piniRecA2B (n+1) k).randCount ∧
    n*(n+1)/2 ≤ (sparseRecA2B (n+1) k).randCount ∧
    n*(n+1)/2 ≤ (pairRecA2B (n+1) k).randCount := by
  by_cases h : n = 0
  · simp [h]
  obtain ⟨a,b,d⟩ := RoundTape.trees (n+1) k (by omega)
  have le : n*(n+1)/2 ≤ RoundTape.need (n+1) k := by
    rw [RoundTape.need,Nat.add_sub_cancel,Nat.mul_comm (n+1) n]
    exact Nat.le_mul_of_pos_left _ (one_le_ksRounds k)
  omega

private theorem left_le (s : ℕ) : Direct.leftCount s ≤ 3*Direct.pairCount s := by
  by_cases h : 2 ≤ s
  · have le := Direct.root_le s h
    have pos : 0 < s*(s-1)/2 := by
      have := Nat.mul_le_mul h (by omega : 1 ≤ s-1)
      omega
    unfold Direct.pairCount at *
    omega
  interval_cases s <;> decide

/-- The dense direct tree has an extension at every share count and width. -/
theorem dense (n k : ℕ) : WithinSize (piniRecA2B (n+1) k) := by
  refine ⟨simulated _ (piniRecA2B_implements _ _) (piniRecA2B_isPINI _ _ _)
    (piniRecA2B_outputsSimulatable _ _) (words n k).1,?_⟩
  rw [piniRecA2B_randCount_eq,piniRecA2B_size_eq,Nat.mul_assoc 3,Nat.mul_assoc 14]
  omega

/-- The sparse direct tree has an extension at every share count and width. -/
theorem sparse (n k : ℕ) : WithinSize (sparseRecA2B (n+1) k) := by
  refine ⟨simulated _ (sparseRecA2B_implements _ _) (sparseRecA2B_isPINI _ _ _)
    (sparseRecA2B_outputsSimulatable _ _) (words n k).2.1,?_⟩
  obtain ⟨a,b⟩ := sparseRecA2B_savings (n+1) k
  rw [piniRecA2B_size_eq,Nat.mul_assoc 14] at a
  rw [b,piniRecA2B_randCount_eq,Nat.mul_assoc 3]
  have := left_le (n+1)
  have := Nat.le_mul_of_pos_left (Direct.pairCount (n+1)) (one_le_ksRounds k)
  omega

/-- The interval tree has an extension even though it preserves low bits. -/
theorem pair (n k : ℕ) : WithinSize (pairRecA2B (n+1) k) := by
  refine ⟨extends_of_flat _ (pairRecA2B_implements _ _) (pairRecA2B_isPINI _ _ _)
    (words n k).2.2 ?_,?_⟩
  · intro a b ha hb
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact congrArg (multiplicity _ 0) (Subsingleton.elim _ _)
    have he (r i) : par (((pairRecA2B (n+1) k).toGadget (wordInterp k)).output 0 r 0 i) =
        false := (pairRecA2B_par _ _ _ _ _).trans par_zero
    rw [preserved_table hk he a ha,preserved_table hk he b hb]
  · rw [(pairRecA2B_cost _ _).1,(pairRecA2B_cost _ _).2,Nat.mul_assoc 2,Nat.mul_assoc 20]
    omega

/-- The refreshed interval tree has an extension on its own tape. -/
theorem strongPair (n k : ℕ) : WithinSize (strongPairA2B (n+1) k) := by
  refine ⟨simulated _ (strongPairA2B_implements _ _) (strongPairA2B_isPINI _ _ _)
    (strongPairA2B_isSNI _ _).outputsSimulatable ?_,?_⟩
  · rw [(strongPairA2B_cost _ _).2,Nat.add_sub_cancel,Nat.mul_comm (n+1) n]
    omega
  · rw [(strongPairA2B_cost _ _).1,(strongPairA2B_cost _ _).2,Nat.mul_assoc 2,Nat.mul_assoc 20]
    omega

/-- The two-share shifted seed is in the same class. -/
theorem shifted (k : ℕ) : WithinSize (n := 1) (shiftSeed k) := by
  refine ⟨simulated _ (shiftSeed_implements k) (shiftSeed_isPINI k 1)
    (shiftSeed_isSNI k).outputsSimulatable ?_,?_⟩
  · rw [(shiftSeed_cost k).2]
  · rw [(shiftSeed_cost k).1,(shiftSeed_cost k).2]
    omega

/-- In the nontrivial range both direct trees separate extension from storage. -/
theorem strict (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∀ c ∈ [piniRecA2B (n+1) k, sparseRecA2B (n+1) k],
      Extends (c.toGadget (wordInterp k)) ∧ ¬ StoresPrefixes (c.toGadget (wordInterp k)) := by
  intro c h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨(dense n k).1,fun e => by
      have := (piniRecA2B_storesPrefixes_iff n k).mp e
      omega⟩
  · exact ⟨(sparse n k).1,fun e => by
      have := (sparseRecA2B_storesPrefixes_iff n k).mp e
      omega⟩

end Masking.PINILimits.PrefixTape
