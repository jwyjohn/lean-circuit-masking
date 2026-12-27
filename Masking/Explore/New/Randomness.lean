/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.OneWord
public import Masking.Explore.New.OutputLaw
public import Masking.Complexity.LowerBound

/-!
# The random word cost of strongly non-interfering B2A

For a fixed input, count the coins that lead to each arithmetic sharing.
For any positive input and output share counts, the counting identity gives
divisibility for an inhabited finite uniform coin space. For `k > 0`, the
minimum `randCount` of a well-formed 1-SNI word circuit converting two Boolean
shares to two arithmetic shares is one. For semantic gadgets on two shares
the divisibility condition is also sufficient at every width.
-/

@[expose] public section

namespace Masking

/-- The last `n` coordinates freely parameterize an additive sharing. -/
def addSharingEquiv {V : Type*} [AddCommGroup V] (n : ℕ) (s : V) :
    (addEncoding (n + 1) V).Sharing s ≃ (Fin n → V) where
  toFun x := fun j => x.val j.succ
  invFun y := ⟨Fin.cons (s - ∑ j, y j) y, by
    simp [addEncoding, Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    have h : ∑ j, x.val j = s := x.property
    rw [Fin.sum_univ_succ] at h
    have hx : s - (∑ j : Fin n, x.val j.succ) = x.val 0 := sub_eq_of_eq_add h.symm
    exact (congrArg (fun a => Fin.cons a (Fin.tail x.val)) hx).trans (Fin.cons_self_tail _)
  right_inv y := by funext j; simp

/-- There are `2^k` words, including the singleton alphabet at width zero. -/
theorem Conversion.word_card (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

open Conversion

/-- Each additive sharing space has one free word per share after the first. -/
theorem card_sharing_addEncoding (n k : ℕ) (s : BitVec k) :
    Fintype.card ((addEncoding (n + 1) (BitVec k)).Sharing s) = (2 ^ k) ^ n := by
  rw [Fintype.card_congr (addSharingEquiv n s), Fintype.card_fun, Fintype.card_fin, word_card]

variable {m n k : ℕ} {R W : Type*}
  {G : Gadget (Fin 1) (Fin 1) (m + 1) (n + 1) (BitVec k) R W}

/-- A full-order SNI converter has the uniform arithmetic law at each fixed input. -/
theorem IsSNI.b2a_uniform [Fintype R] [Nonempty R] [DecidableEq W]
    (h : IsSNI G n) (hc : Implements G (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) (x : Fin 1 → Fin (m + 1) → BitVec k) :
    SameDist (fun r => G.output x r 0)
      (fun y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0)) => y.val) := by
  refine IsSNI.uniform_output (G := G) h hc 0 ?_ x
  intro s
  obtain ⟨z, hz⟩ := xorEncoding_isSurjective m k s
  exact ⟨fun _ => z, hz⟩

/-- For each valid result the count times the number of sharings equals
the size of the coin space. -/
theorem IsSNI.b2a_count [Fintype R] [Nonempty R] [DecidableEq W]
    (h : IsSNI G n) (hc : Implements G (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) (x : Fin 1 → Fin (m + 1) → BitVec k)
    (y : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0))) :
    count (fun r => G.output x r 0) y.val * (2 ^ k) ^ n = Fintype.card R := by
  have e := h.b2a_uniform hc x y.val
  have hy : count (fun z : (addEncoding (n + 1) (BitVec k)).Sharing (xorSum (x 0)) =>
      z.val) y.val = 1 := by
    unfold count
    rw [Finset.card_eq_one]
    exact ⟨y, by ext z; simp [Subtype.ext_iff]⟩
  rwa [hy, one_mul, card_sharing_addEncoding] at e

/-- A B2A with `n + 1` output shares and order `n` SNI needs a multiple
of `(2^k)^n` equally likely random choices. -/
theorem IsSNI.b2a_dvd_card [Fintype R] [Nonempty R] [DecidableEq W]
    (h : IsSNI G n) (hc : Implements G (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) :
    (2 ^ k) ^ n ∣ Fintype.card R := by
  let x : Fin 1 → Fin (m + 1) → BitVec k := fun _ _ => 0
  let y := (addSharingEquiv n (xorSum (x 0))).symm (fun _ => 0)
  exact ⟨_, (h.b2a_count hc x y).symm.trans (Nat.mul_comm _ _)⟩

/-- A finite inhabited uniform coin space supports a correct 1-SNI conversion
from two Boolean shares to two arithmetic shares exactly when its size is a
multiple of the word alphabet size. The witness keeps every circuit wire. -/
theorem exists_b2a_isSNI_iff (k : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    (∃ (W : Type) (_ : DecidableEq W) (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
      Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) id ∧ IsSNI G 1) ↔
    2 ^ k ∣ Fintype.card R := by
  constructor
  · rintro ⟨W, inst, G, hc, h⟩
    simpa only [pow_one] using h.b2a_dvd_card hc
  rintro ⟨m, hm⟩
  let C := Fin 1 → BitVec k
  let e : R ≃ C × Fin m := Fintype.equivOfCardEq (by
    simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, word_card, pow_one]
    exact hm)
  have : Nonempty (C × Fin m) := Nonempty.map e ‹Nonempty R›
  let W := Option (Cslib.Circuits.Wire 3 7)
  let G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) C W := (oneWordB2A k).toGadget (wordInterp k)
  let H : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W :=
    { wire := fun w x r => G.wire w x (e r).1, out := G.out }
  refine ⟨W, inferInstance, H, fun x r => oneWordB2A_implements k x (e r).1, ?_⟩
  have law (P : Finset W) (x : Fin 1 → Fin 2 → BitVec k) :
      SameDist (H.obs P x) (G.obs P x) :=
    (sameDist_comp_equiv e (fun p => G.obs P x p.1)).trans (sameDist_fst (G.obs P x))
  intro P O hPO
  obtain ⟨S, hS, hs⟩ := oneWordB2A_isSNI k P O hPO
  refine ⟨S, hS, fun x y hxy => ?_⟩
  exact (law (P ∪ G.outWires O) x).trans
    ((hs x y hxy).trans (law (P ∪ G.outWires O) y).symm)

/-- The random word count is at least the SNI order for a B2A with one
more output share than that order and a positive word width. -/
theorem b2a_sni_randCount_le (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (m + 1) (n + 1))
    (hc : IsSNIImpl (wordInterp k) (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id n c) : n ≤ c.randCount := by
  have hd := hc.2.2.b2a_dvd_card hc.2.1
  have he := Nat.le_of_dvd Fintype.card_pos hd
  rw [Fintype.card_fun, Fintype.card_fin, word_card] at he
  exact (Nat.pow_le_pow_iff_right (Nat.one_lt_two_pow hk.ne')).mp he

/-- For `k > 0`, the minimum `randCount` of a well-formed 1-SNI word circuit
converting two Boolean shares to two arithmetic shares is one. -/
theorem b2a_sni_randCount_eq_one (k : ℕ) (hk : 0 < k) :
    sniComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (id : (Fin 1 → BitVec k) → Fin 1 → BitVec k) 1 MaskedCircuit.randCount = 1 := by
  apply le_antisymm
  · have h : IsSNIImpl (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        id 1 (oneWordB2A k) :=
      ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (oneWordB2A_buildOk k),
        oneWordB2A_implements k, oneWordB2A_isSNI k⟩
    simpa only [oneWordB2A_randCount, Nat.cast_one] using
      (sniComplexity_le _ _ _ _ MaskedCircuit.randCount h)
  · apply le_minCost_iff.mpr
    intro c hc
    exact_mod_cast b2a_sni_randCount_le hk c hc

end Masking
