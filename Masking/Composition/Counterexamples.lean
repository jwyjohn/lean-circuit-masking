/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.NI
public import Masking.Composition.CircuitCell
public import Masking.Gadgets.Mult

/-!
# Counterexamples to dropping either graph hypothesis

The theorem `Masking.Network.isNI` has two hypotheses on the graph: the condition `SingleUse` on
the uses of each sharing, and at most one output for each cell. This file gives one network for
each of the two hypotheses. In each network, the other hypotheses hold for the order one and the
conclusion is false for the order one. Thus the theorem is false without the hypothesis. (A network
without the condition `SingleUse` can be NI. See `Masking.sumProduct_isNI`.)

* `Masking.squareIsw`: the ISW multiplication of a sharing with itself, with `n` shares of `k` bits.
  The sharing has two uses. The cell is `(n - 1)`-SNI. Thus it is 1-NI for `2 ≤ n`
  (`IsSNI.isNI`, `IsNI.mono`). The network is not 1-NI for `2 ≤ n` and `1 ≤ k`. It is not 1-probing
  secure for `n = 2` and `1 ≤ k`.
* `Masking.swapXor`: a cell with two outputs (a copy of the input, and the input with its two
  shares exchanged), and then the share-wise XOR of the two outputs. The network has two shares of
  one bit. Each sharing has at most one use. (The final XOR output has no use.) The network is not
  1-NI: an output share is the secret.

The patterns come from `docs/research/03-security-notions-and-composition.md`, Section 8 (c).
The second pattern of the note has a copy gadget and an exchange gadget. Here, `swapCell` joins the
two gadgets in one cell. Thus each sharing has at most one use.
-/

@[expose] public section

namespace Masking

open Network

/-- A wire that uses two different shares of one input needs both shares. Thus the gadget is not
NI for the order one. The values `a` and `b` show that the function `F` uses its two arguments. -/
theorem not_isNI_one_of_two_shares {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R] [Nonempty R]
    [DecidableEq V] {G : Gadget ι κ nI nO V R W} (w : W) (i : ι) {j j' : Fin nI} (hj : j ≠ j')
    (F : V → V → V) (hw : ∀ x r, G.wire w x r = F (x i j) (x i j')) {a b : V}
    (h₁ : F b b ≠ F a b) (h₂ : F b b ≠ F b a) : ¬ IsNI G 1 := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {w} (by simp)
  have hc : (S i).card ≤ 1 := (hS i).trans (by simp)
  have key (y : Fin nI → V) (hy : ∀ m ∈ S i, y m = b) : F b b = F (y j) (y j') := by
    obtain ⟨e, he⟩ := (hs (fun _ _ => b) (fun i' m => if m ∈ S i' then b else y m)
      (fun i' m hm => by simp [hm])).exists_equiv
    have hv := congrFun (he (Classical.arbitrary R)) ⟨w, Finset.mem_singleton_self w⟩
    simp only [Gadget.obs_apply, hw] at hv
    have hy' (m : Fin nI) : (if m ∈ S i then b else y m) = y m := by
      split
      · exact (hy m ‹_›).symm
      · rfl
    rw [hy', hy'] at hv
    exact hv.symm
  by_cases hm : j ∈ S i
  · have hm' : j' ∉ S i := fun hm' => hj (Finset.card_le_one.mp hc j hm j' hm')
    refine h₂ ((key (fun m => if m = j' then a else b) fun m hmS => ?_).trans (by simp [hj]))
    have hne : m ≠ j' := fun he => hm' (he ▸ hmS)
    simp [hne]
  · refine h₁ ((key (fun m => if m = j then a else b) fun m hmS => ?_).trans (by simp [hj.symm]))
    have hne : m ≠ j := fun he => hm (he ▸ hmS)
    simp [hne]

/-! ### Fan-out: the ISW multiplication of a sharing with itself -/

/-- The ISW multiplication of a sharing with itself. -/
def squareIsw (n k : ℕ) : Network (BitVec k) n (Fin 1) (Fin 1 ⊕ Fin 1) :=
  Network.nil.snoc (wordCell (iswMul n k)) fun _ => 0

/-- The only cell is the ISW multiplication. -/
theorem squareIsw_cells (n k : ℕ) : (squareIsw n k).cells = [wordCell (iswMul n k)] := rfl

/-- All cells of the network are SNI. -/
theorem squareIsw_cells_isSNI (n k : ℕ) : ∀ C ∈ (squareIsw n k).cells, C.IsSNI (n - 1) := by
  intro C hC
  rw [squareIsw_cells, List.mem_singleton] at hC
  rw [hC]
  exact iswMul_isSNI n k

/-- All cells of the network have one output. -/
theorem squareIsw_cells_out (n k : ℕ) : ∀ C ∈ (squareIsw n k).cells, Subsingleton C.Out := by
  intro C hC
  rw [squareIsw_cells, List.mem_singleton] at hC
  rw [hC]
  exact inferInstanceAs (Subsingleton (Fin 1))

/-- The network does not have the condition of `Masking.Network.isNI`: the input has two uses, and
the ISW multiplication is not a refresh because it has two inputs. -/
theorem squareIsw_not_singleUse (n k t : ℕ) : ¬ (squareIsw n k).SingleUse t := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hx : ¬ (wordCell (iswMul n k)).IsRefresh t := fun hr => h01 (hr.1.elim _ _)
  exact h01 (Sum.inr_injective (h (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) rfl hx hx))

/-- The network does not have the condition of `Masking.Network.isNI_of_singlePath`, for each choice
of the strong cells: two paths go from the input to the multiplication. -/
theorem squareIsw_not_singlePath (n k : ℕ) (strong : Cell (BitVec k) n → Bool) :
    ¬ (squareIsw n k).SinglePath strong := by
  intro h
  have h₂ : ∑ _a : Fin 2, 1 ≤ 1 := h.2 (0 : Fin 1)
  simp at h₂

/-- One wire of the ISW multiplication is the product of share 0 of the first input and share 1 of
the second input. The library has the same statement as a private lemma. -/
private theorem iswMul_cross (m k : ℕ) :
    ∃ w, ∀ x r, ((iswMul (m + 2) k).toGadget (wordInterp k)).wire w x r = x 0 0 &&& x 1 1 := by
  let n := m + 2
  let r := n * (n - 1) / 2
  let s := BuildState.empty (wordSignature k) (2 * n + r)
  have hcnt := ISW.pairs_count n
  have hlen : (iswPairs n).length = r := by omega
  have hall : ∀ p ∈ iswPairs n, p.1 < p.2 ∧ p.2 < n := fun ⟨_, _⟩ h => ISW.mem_pairs.mp h
  obtain ⟨table, u, eu, hu, hp⟩ := ISW.run_pairs s (iswPairs n) hall
    (by simp [s, BuildState.empty, hlen])
  obtain ⟨e, he⟩ := ISW.entries u table hp
  obtain ⟨ys, t, et, ht, _⟩ := ISW.run_rows u table e he
  have eb : (iswMulBody n k).run' = ([ys], t) := by
    have len : (shareIds n 0).length = n := by simp [shareIds]
    change iswMulBody n k s = _
    simp only [iswMulBody, iswMulM, BuildM.bind_apply, BuildM.pure_apply, len, eu, et]
  obtain ⟨rest, hrest⟩ : ∃ rest, iswPairs n = (0, 1) :: rest := by
    simp [n, iswPairs, List.range_succ_eq_map]
  obtain ⟨a, ha, hv⟩ : ∃ a, a < 2 * n + r + u.size ∧
      ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k),
        Word.valAt u (Word.inputs x ρ) a = x 0 0 &&& x 1 1 := by
    rw [hrest] at eu hall hlen
    rw [List.length_cons] at hlen
    obtain ⟨s₀, e₀, h₀⟩ := Word.run_rand s (randId 2 n 0)
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s₀ (ISW.valid_share s₀ 0 0) (ISW.valid_share s₀ 1 1)
    have hr : randId 2 n 0 + s.nextRand < 2 * n + r + s₁.size := by
      change 2 * n + 0 < _
      omega
    obtain ⟨s₂, e₂, h₂, _⟩ := Word.run_xor s₁ hr h₁.last
    obtain ⟨s₃, e₃, h₃, _⟩ := Word.run_and s₂ (ISW.valid_share s₂ 0 1) (ISW.valid_share s₂ 1 0)
    obtain ⟨s₄, e₄, h₄, _⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have step := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
    obtain ⟨table', t', et', ht', _⟩ := ISW.run_pairs s₄ rest
      (fun p hp' => hall p (by simp [hp'])) (by
        rw [step.rand]
        change 0 + _ + _ ≤ _
        omega)
    have eai := ISW.get_share s 0 (0 : Fin n)
    have eaj := ISW.get_share s 0 (1 : Fin n)
    have ebi := ISW.get_share s 1 (0 : Fin n)
    have ebj := ISW.get_share s 1 (1 : Fin n)
    have hu' : u = t' := by
      simp only [Fin.val_zero, Fin.val_one] at eai eaj ebi ebj e₁ e₂ e₃
      simp only [iswPairsM, BuildM.bind_apply, BuildM.pure_apply, eai, eaj, ebi, ebj,
        e₀, e₁, e₂, e₃, e₄, et'] at eu
      exact (congrArg Prod.snd eu).symm
    subst hu'
    have keep := ((h₂.trans h₃).trans h₄).trans ht'
    refine ⟨_, keep.valid h₁.last, fun x ρ => ?_⟩
    rw [keep.old _ _ h₁.last, v₁, Word.valAt_share, Word.valAt_share]
  refine ⟨resolve (2 * n + r) (iswMulBody n k).run'.2.size a, fun x ρ => ?_⟩
  refine (Word.wire_val (o := n) (iswMulBody n k) x ρ a).trans ?_
  rw [eb]
  exact (ht.old _ _ ha).trans (hv x ρ)

/-- With at least two shares of at least one bit, the ISW multiplication of a sharing with itself is
not NI for the order one. Its cell is SNI for the order `n - 1`, and `1 ≤ n - 1`. Thus
`Masking.Network.isNI` is false without the condition `SingleUse`. -/
theorem squareIsw_not_isNI (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsNI (squareIsw n k).toGadget 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w, hw⟩ := iswMul_cross m k
  have hne : BitVec.allOnes k &&& BitVec.allOnes k ≠ 0 := by
    intro h
    have h := congrArg BitVec.toNat h
    have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simp at h
    omega
  have : Nonempty (squareIsw (m + 2) k).Rand := ⟨(PUnit.unit, fun _ => 0)⟩
  exact not_isNI_one_of_two_shares (G := (squareIsw (m + 2) k).toGadget) (.inr w) (0 : Fin 1)
    (j := 0) (j' := 1) (by simp) (· &&& ·) (fun x r => hw (fun _ => x 0) r.2)
    (a := 0) (b := BitVec.allOnes k) (by simpa using hne) (by simpa using hne)

/-- With two shares of at least one bit, the ISW multiplication of a sharing with itself is not
probing secure for the order one. The wire `x₀ * x₁` can have the value `1…1` if the secret is `0`.
It cannot have this value if the secret is `1…1`. -/
theorem squareIsw_two_not_isProbingSecure (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsProbingSecure (squareIsw 2 k).toGadget (xorEncoding 2 k) 1 := by
  intro h
  obtain ⟨w, hw⟩ : ∃ w : (squareIsw 2 k).Wire, ∀ x r,
      (squareIsw 2 k).toGadget.wire w x r = x 0 0 &&& x 0 1 := by
    obtain ⟨w, hw⟩ := iswMul_cross 0 k
    exact ⟨.inr w, fun x r => hw (fun _ => x 0) r.2⟩
  have hne : BitVec.allOnes k ≠ 0 := by
    intro h
    have h := congrArg BitVec.toNat h
    have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simp at h
    omega
  let r : (squareIsw 2 k).Rand := (PUnit.unit, fun _ => 0)
  have hd := h {w} (Finset.card_singleton w).le (fun _ => 0) (fun _ => BitVec.allOnes k)
    (fun _ => BitVec.allOnes k)
  have hz : count (fun p : ((i : Fin 1) → (xorEncoding 2 k).Sharing (BitVec.allOnes k)) ×
      (squareIsw 2 k).Rand => (squareIsw 2 k).toGadget.obs {w} (fun i => (p.1 i).1) p.2)
      (fun _ => BitVec.allOnes k) = 0 := by
    refine (count_eq_zero_iff _ _).mpr fun q hq => hne ?_
    have hv : (q.1 0).1 0 &&& (q.1 0).1 1 = BitVec.allOnes k :=
      (hw (fun i => (q.1 i).1) q.2).symm.trans
        (congrFun hq ⟨w, Finset.mem_singleton_self w⟩)
    obtain ⟨h₀, h₁⟩ := BitVec.and_eq_allOnes_iff.mp hv
    have hs : (q.1 0).1 0 ^^^ ((q.1 0).1 1 ^^^ 0) = BitVec.allOnes k := (q.1 0).2
    rw [h₀, h₁] at hs
    simpa using hs.symm
  rw [hz, Nat.zero_mul] at hd
  rcases Nat.mul_eq_zero.mp hd with hc | hc
  · refine (count_eq_zero_iff _ _).mp hc
      (fun _ => ⟨fun _ => BitVec.allOnes k, by simp [xorEncoding, xorSum]⟩, r) ?_
    funext v
    obtain ⟨v, hv⟩ := v
    cases Finset.mem_singleton.mp hv
    exact (hw (fun _ _ => BitVec.allOnes k) r).trans (by simp)
  · refine (Fintype.card_eq_zero_iff.mp hc).elim
      (fun _ => ⟨fun j => if j = 0 then BitVec.allOnes k else 0, ?_⟩, r)
    simp [xorEncoding, xorSum]

/-! ### A cell with two outputs -/

/-- A cell with one input and two outputs for two shares. The first output is the input. The second
output is the input with its two shares exchanged. -/
def swapCell : Cell Bool 2 :=
  ⟨Fin 1, Fin 2, Unit, Fin 2 × Fin 2,
    { wire := fun w x _ => x 0 (w.1 + w.2)
      out := fun b j => (b, j) }⟩

/-- The share-wise XOR of two sharings with two shares. The wires are the output shares. -/
def xorCell : Cell Bool 2 :=
  ⟨Fin 2, Fin 1, Unit, Fin 2,
    { wire := fun j x _ => x 0 j ^^ x 1 j
      out := fun _ j => j }⟩

/-- The network that applies the share-wise XOR to the two outputs of `swapCell`. -/
def swapXor : Network Bool 2 (Fin 1) ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) :=
  (Network.nil.snoc swapCell id).snoc xorCell fun a => .inr a

/-- The two cells are NI for each order. -/
theorem swapXor_cells_isNI (t : ℕ) : ∀ C ∈ swapXor.cells, C.IsNI t := by
  intro C hC
  have hl : swapXor.cells = [swapCell, xorCell] := rfl
  rw [hl, List.mem_pair] at hC
  rcases hC with rfl | rfl
  · refine isNI_of_share_local swapCell.gadget (fun (w : Fin 2 × Fin 2) => ?_) t
    refine ⟨fun _ => {w.1 + w.2}, fun _ => (Finset.card_singleton _).le, fun x x' hx _ => ?_⟩
    exact hx (0 : Fin 1) _ (Finset.mem_singleton_self _)
  · refine isNI_of_share_local xorCell.gadget (fun (w : Fin 2) => ?_) t
    refine ⟨fun _ => {w}, fun _ => (Finset.card_singleton _).le, fun x x' hx _ => ?_⟩
    exact congrArg₂ xor (hx (0 : Fin 2) _ (Finset.mem_singleton_self _))
      (hx (1 : Fin 2) _ (Finset.mem_singleton_self _))

/-- Each sharing of the network has at most one use. -/
theorem swapXor_singleUse (t : ℕ) : swapXor.SingleUse t := by
  rintro ((⟨⟨⟩⟩ | a) | a) ((⟨⟨⟩⟩ | b) | b) he _ _
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subsingleton.elim (α := Fin 1) a b)
  · cases he
  · cases he
  · exact congrArg Sum.inr (Sum.inr_injective (Sum.inl_injective he))

/-- The network is not NI for the order one. Thus `Masking.Network.isNI` is false without the
condition on the number of outputs. -/
theorem swapXor_not_isNI : ¬ IsNI swapXor.toGadget 1 := by
  have : Nonempty swapXor.Rand := ⟨((PUnit.unit, ()), ())⟩
  exact not_isNI_one_of_two_shares (G := swapXor.toGadget) (.inr (0 : Fin 2)) (0 : Fin 1)
    (j := 0) (j' := 1) (by decide) xor (fun _ _ => rfl) (a := false) (b := true)
    (by decide) (by decide)

/-- The network does not have the condition `SinglePath`, for each choice of the strong cells: two
paths go from the vertex of `swapCell` to the XOR, one from each output. -/
theorem swapXor_not_singlePath (strong : Cell Bool 2 → Bool) : ¬ swapXor.SinglePath strong := by
  intro h
  have h₂ : ∑ _a : Fin 2, 1 ≤ 1 := h.2 (.inr ())
  simp at h₂

end Masking
