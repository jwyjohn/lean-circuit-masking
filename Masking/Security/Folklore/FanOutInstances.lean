/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Folklore.FanOut
public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult

/-!
# Fan-out breaks composition: two families of instances

A gadget with two inputs gets the same sharing on its two inputs. The encoding is Boolean masking
with `n` shares. For an `(n - 1)`-NI gadget, the theorem `Masking.IsNI.fanOut_two_isProbingSecure`
gives probing security for each order `t` with `2 * t < n`. This file gives two families of gadgets
for which this condition is exact, for each number of shares `n ≥ 1` and each word size `k ≥ 1`.

* The ISW multiplication. It is `(n - 1)`-SNI. With the same sharing on its two inputs, it is
  `t`-probing secure if and only if `2 * t < n`.
* Linear gadgets only. Copy a sharing, reverse the sequence of the shares of one copy, and apply the
  share-wise XOR. Each of the three gadgets is NI for each order. The result is `t`-probing secure
  if and only if `2 * t < n`.

The smallest parameters with `1 ≤ t < n` and `n ≤ 2 * t` are two shares and the order one. This file
gives the instance of each family for these parameters. The reversal of two shares is the exchange
of the two shares, and the output share 0 is the secret. The file does not claim that these
instances have the smallest number of gates or wires.

Each family has two forms of the fan-out: the re-indexing `Gadget.mapInputs`, and the composition
with the copy gadget `Gadget.dup`. The exact orders are the same.

## Main definitions

* `Masking.xorPair n k`: the share-wise XOR `Masking.xorGadget` with its two inputs indexed by
  `Unit ⊕ Unit`.
* `Masking.permXor n k e`: the composition of `xorPair` with a permutation of the shares of the
  second input. Output share `j` is `a j ⊕ b (e j)`.

## Main statements

* `Masking.not_isProbingSecure_of_pairs`: the attack with one probe for each pair of shares, and one
  probe on the middle share if `n` is odd.
* `Masking.iswMul_fanOut_isProbingSecure_iff`, `Masking.permXor_fanOut_isProbingSecure_iff`:
  the exact orders of the two families for the re-indexing `Gadget.mapInputs`.
* `Masking.iswMul_comp_dup_isProbingSecure_iff`, `Masking.permXor_comp_dup_isProbingSecure_iff`:
  the exact orders of the two families for the composition with the copy gadget.
* `Masking.iswMul_two_fanOut`, `Masking.domAnd_fanOut`, `Masking.swap_two_fanOut`: the instances
  with two shares.
* `Masking.iswMul_comp_dup_not_isNI`: a counterexample to the statement of `Masking.IsNI.comp`
  without the condition `[Unique κ]` on the middle type.
* `Masking.comp_refresh_not_isNI_of_isNI`: a counterexample to the statement of
  `Masking.IsNI.comp_refresh` with NI in place of SNI for the gadget `Rf`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {κ R W : Type*} {n nO k : ℕ}

/-! ### The attack -/

/-- The attack on a fan-out. The adversary puts one probe on each pair of the shares `j` and
`n - 1 - j`. The probe gives a function `f` of the two shares. If the value of the probe is `f c c`,
the two shares are equal. If `n` is odd, the adversary also puts one probe on the share in the
middle. The adversary waits for this result: each pair probe reads `f c c`, and the probe on the
middle share reads zero. Then the secret is zero. This result is possible for the secret zero. Thus
the gadget is not `t`-probing secure for `n ≤ 2 * t`. -/
theorem not_isProbingSecure_of_pairs [Fintype R] [Nonempty R]
    {G : Gadget Unit κ n nO (BitVec k) R W} (hk : 1 ≤ k) (hn : 1 ≤ n) (c : BitVec k)
    (f : BitVec k → BitVec k → BitVec k) (hf : ∀ a b, f a b = f c c → a = b)
    (hpair : ∀ j : Fin n, j < j.rev → ∃ w, ∀ x r, G.wire w x r = f (x () j) (x () j.rev))
    (hmid : ∀ j : Fin n, j.rev = j → ∃ w, ∀ x r, G.wire w x r = x () j) {t : ℕ}
    (ht : n ≤ 2 * t) : ¬ IsProbingSecure G (xorEncoding n k) t := by
  classical
  have hex (j : Fin n) : ∃ w, (j.rev = j → ∀ x r, G.wire w x r = x () j) ∧
      (j < j.rev → ∀ x r, G.wire w x r = f (x () j) (x () j.rev)) := by
    rcases lt_trichotomy j j.rev with h | h | h
    · obtain ⟨w, hw⟩ := hpair j h
      exact ⟨w, fun h' => absurd h'.symm h.ne, fun _ => hw⟩
    · obtain ⟨w, hw⟩ := hmid j h.symm
      exact ⟨w, fun _ => hw, fun h' => absurd h h'.ne⟩
    · obtain ⟨w, _⟩ := hpair j.rev (by rwa [Fin.rev_rev])
      exact ⟨w, fun h' => absurd h' h.ne, fun h' => absurd h' h.asymm⟩
  choose w hw₁ hw₂ using hex
  let H : Finset (Fin n) := Finset.univ.filter fun j => j ≤ j.rev
  have hH : H.card ≤ t := by
    refine (Finset.card_le_card_of_injOn (t := Finset.range t) (fun j => j.val) ?_
      fun a _ b _ h => Fin.ext h).trans_eq (Finset.card_range t)
    intro j hj
    have hj := (Finset.mem_filter.mp hj).2
    rw [Fin.le_def, Fin.val_rev] at hj
    have hj' : j.val < t := by omega
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj')
  let x : Unit → Fin n → BitVec k := fun _ j => if j.rev = j then 0 else c
  have hx : xorSum (x ()) = 0 := by
    refine xorSum_eq_zero_of_rev _ (fun j => ?_) fun j hj => ite_eq_left hj
    simp only [x, Fin.rev_rev, eq_comm]
  refine not_isProbingSecure_of_reach (H.image w) (Finset.card_image_le.trans hH)
    (s := fun _ => 0) (s' := fun _ => 1) x (fun _ => hx) (Classical.arbitrary R) (fun _ => ?_) ?_
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact xorEncoding_isSurjective m k 1
  · intro x' hx' r' he
    have hprobe (j : Fin n) (hj : j ≤ j.rev) := he (w j)
      (Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    have hlt (j : Fin n) (hj : j < j.rev) : x' () j = x' () j.rev := by
      have h := hprobe j hj.le
      rw [hw₂ j hj, hw₂ j hj] at h
      have h₁ : x () j = c := ite_eq_right hj.ne'
      have h₂ : x () j.rev = c := ite_eq_right (by rw [Fin.rev_rev]; exact hj.ne)
      rw [h₁, h₂] at h
      exact hf _ _ h
    have h₀ : xorSum (x' ()) = 0 := by
      refine xorSum_eq_zero_of_rev _ (fun j => ?_) fun j hj => ?_
      · rcases lt_trichotomy j j.rev with h | h | h
        · exact (hlt j h).symm
        · rw [← h]
        · simpa only [Fin.rev_rev] using hlt j.rev (by rwa [Fin.rev_rev])
      · have h := hprobe j hj.ge
        rw [hw₁ j hj, hw₁ j hj] at h
        exact h.trans (ite_eq_left hj)
    exact one_ne_zero_bitVec hk ((hx' ()).symm.trans h₀)

/-- For a gadget with at most two inputs that is `(n - 1)`-NI, the gadget with the same sharing on
each input is `t`-probing secure for `2 * t < n`. The encoding is Boolean masking with `n`
shares. -/
theorem IsNI.fanOut_two_isProbingSecure {ι : Type*} [Fintype ι] [Fintype R] [DecidableEq W]
    {G : Gadget ι κ n nO (BitVec k) R W} (h : IsNI G (n - 1)) (hι : Fintype.card ι ≤ 2) {t : ℕ}
    (ht : 2 * t < n) : IsProbingSecure (G.mapInputs fun _ => ()) (xorEncoding n k) t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (h.mono (by omega)).mapInputs_isProbingSecure (m := 2)
    (fun _ => (Finset.card_le_univ _).trans hι) ((xorEncoding_isPrivate m k).mono (by omega))

/-! ### The ISW multiplication with the same sharing on its two inputs -/

/-- For each pair `(i, j)` in the list, the program has a wire with the product of share `i` of the
first input and share `j` of the second input. -/
private theorem run_pairs_product {r : ℕ} (s : Word.State k (2 * n + r)) (ps : List (ℕ × ℕ))
    (hp : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n) (hr : s.nextRand + ps.length ≤ r) (i j : Fin n)
    (h : (i.val, j.val) ∈ ps) :
    ∃ a, a < 2 * n + r +
        (iswPairsM (randId 2 n 0) (shareIds n 0) (shareIds n 1) ps s).2.size ∧
      ∀ (x : Fin 2 → Fin n → BitVec k) (ρ : Fin r → BitVec k),
        Word.valAt (iswPairsM (randId 2 n 0) (shareIds n 0) (shareIds n 1) ps s).2
          (Word.inputs x ρ) a = x 0 i &&& x 1 j := by
  induction ps generalizing s with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨i', j'⟩ := p
    have hlt := hp (i', j') (by simp)
    change i' < j' ∧ j' < n at hlt
    let u : Fin n := ⟨i', hlt.1.trans hlt.2⟩
    let v : Fin n := ⟨j', hlt.2⟩
    obtain ⟨s₀, e₀, h₀⟩ := Word.run_rand s (randId 2 n 0)
    obtain ⟨s₁, e₁, h₁, v₁⟩ := Word.run_and s₀ (ISW.valid_share s₀ 0 u) (ISW.valid_share s₀ 1 v)
    have ha : randId 2 n 0 + s.nextRand < 2 * n + r + s₁.size := by
      change 2 * n + s.nextRand < 2 * n + r + s₁.size
      rw [List.length_cons] at hr
      omega
    obtain ⟨s₂, e₂, h₂, _⟩ := Word.run_xor s₁ ha h₁.last
    obtain ⟨s₃, e₃, h₃, _⟩ := Word.run_and s₂ (ISW.valid_share s₂ 0 v) (ISW.valid_share s₂ 1 u)
    obtain ⟨s₄, e₄, h₄, _⟩ := Word.run_xor s₃ (h₃.valid h₂.last) h₃.last
    have step := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
    have hr' : s₄.nextRand + ps.length ≤ r := by
      rw [step.rand]
      simp at hr
      omega
    have hp' : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n := fun p hp' => hp p (by simp [hp'])
    obtain ⟨table, t, et, ht, _⟩ := ISW.run_pairs s₄ ps hp' hr'
    have hrun : (iswPairsM (randId 2 n 0) (shareIds n 0) (shareIds n 1) ((i', j') :: ps) s).2
        = t := by
      have eai := ISW.get_share s 0 u
      have eaj := ISW.get_share s 0 v
      have ebi := ISW.get_share s 1 u
      have ebj := ISW.get_share s 1 v
      simp only [Fin.val_zero, Fin.val_one, u, v] at eai eaj ebi ebj e₁ e₂ e₃
      simp only [iswPairsM, BuildM.bind_apply, BuildM.pure_apply, eai, eaj, ebi, ebj,
        e₀, e₁, e₂, e₃, e₄, et]
    rw [hrun]
    rcases List.mem_cons.mp h with he | hmem
    · have hi : i = u := Fin.ext (congrArg Prod.fst he)
      have hj : j = v := Fin.ext (congrArg Prod.snd he)
      subst hi hj
      have keep := ((h₂.trans h₃).trans h₄).trans ht
      refine ⟨_, keep.valid h₁.last, fun x ρ => ?_⟩
      rw [keep.old _ _ h₁.last, v₁, Word.valAt_share, Word.valAt_share]
    · have hih := ih s₄ hp' hr' hmem
      rwa [et] at hih

/-- The ISW multiplication has a wire with the product of share `i` of the first input and share
`j` of the second input, for each `i < j`. -/
theorem iswMul_product_wire (n k : ℕ) {i j : Fin n} (hij : i < j) :
    ∃ w, ∀ x ρ, ((iswMul n k).toGadget (wordInterp k)).wire w x ρ = x 0 i &&& x 1 j := by
  let r := n * (n - 1) / 2
  let s := BuildState.empty (wordSignature k) (2 * n + r)
  have hcnt := ISW.pairs_count n
  have hall : ∀ p ∈ iswPairs n, p.1 < p.2 ∧ p.2 < n := fun ⟨_, _⟩ h => ISW.mem_pairs.mp h
  have hr : s.nextRand + (iswPairs n).length ≤ r := by
    change 0 + _ ≤ n * (n - 1) / 2
    omega
  obtain ⟨table, u, eu, hu, hp⟩ := ISW.run_pairs s (iswPairs n) hall hr
  obtain ⟨a, ha, hv⟩ := run_pairs_product s (iswPairs n) hall hr i j
    (ISW.mem_pairs.mpr ⟨hij, j.isLt⟩)
  rw [eu] at ha hv
  obtain ⟨e, he⟩ := ISW.entries u table hp
  obtain ⟨ys, t, et, ht, _⟩ := ISW.run_rows u table e he
  have eb : (iswMulBody n k).run' = ([ys], t) := by
    have len : (shareIds n 0).length = n := by simp [shareIds]
    change iswMulBody n k s = _
    simp only [iswMulBody, iswMulM, BuildM.bind_apply, BuildM.pure_apply, len, eu, et]
  refine ⟨resolve (2 * n + r) (iswMulBody n k).run'.2.size a, fun x ρ => ?_⟩
  refine (Word.wire_val (o := n) (iswMulBody n k) x ρ a).trans ?_
  rw [eb]
  exact (ht.old _ _ ha).trans (hv x ρ)

/-- The input shares of the ISW multiplication are wires. -/
theorem iswMul_inputsProbeable (n k : ℕ) :
    ((iswMul n k).toGadget (wordInterp k)).InputsProbeable :=
  (MaskedCircuit.complete_build 2 n n 1 _ (iswMulBody n k)).inputsProbeable _

/-- **The ISW multiplication with the same sharing on its two inputs.** The gadget is
`(n - 1)`-SNI (`iswMul_isSNI`). With the same sharing on its two inputs, it is `t`-probing secure
if and only if `2 * t < n`. The number of shares and the word size are at least one. The attack uses
the products `a j ∧ a (n - 1 - j)`. If `n` is odd, it also uses the input wire of the middle
share. -/
theorem iswMul_fanOut_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure (((iswMul n k).toGadget (wordInterp k)).mapInputs fun _ => ())
      (xorEncoding n k) t ↔ 2 * t < n := by
  constructor
  · intro h
    by_contra ht
    refine not_isProbingSecure_of_pairs hk hn (BitVec.allOnes k) (· &&& ·) ?_ ?_ ?_
      (Nat.le_of_not_lt ht) h
    · intro a b hab
      simp only [BitVec.and_self] at hab
      apply BitVec.eq_of_getLsbD_eq
      intro l hl
      have := congrArg (fun z => z.getLsbD l) hab
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hl, decide_true,
        Bool.and_eq_true] at this
      rw [this.1, this.2]
    · intro j hj
      obtain ⟨w, hw⟩ := iswMul_product_wire n k hj
      exact ⟨w, fun x ρ => hw (fun _ => x ()) ρ⟩
    · intro j _
      obtain ⟨w, hw⟩ := iswMul_inputsProbeable n k 0 j
      exact ⟨w, fun x ρ => hw (fun _ => x ()) ρ⟩
  · exact (iswMul_isSNI n k).isNI.fanOut_two_isProbingSecure (by simp)

/-- The ISW multiplication after the copy gadget has the same exact orders as the ISW
multiplication with the same sharing on its two inputs. -/
theorem iswMul_comp_dup_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure (((iswMul n k).toGadget (wordInterp k)).comp (Gadget.dup (Fin 2) n (BitVec k)))
      (xorEncoding n k) t ↔ 2 * t < n :=
  (isProbingSecure_comp_dup_iff (iswMul_inputsProbeable n k)).trans
    (iswMul_fanOut_isProbingSecure_iff n k hn hk)

/-- **Instance with two shares, nonlinear.** The ISW multiplication with two shares is 1-SNI. With
the same sharing on its two inputs, it is not 1-probing secure. -/
theorem iswMul_two_fanOut (k : ℕ) (hk : 1 ≤ k) :
    IsSNI ((iswMul 2 k).toGadget (wordInterp k)) 1 ∧
      ¬ IsProbingSecure (((iswMul 2 k).toGadget (wordInterp k)).mapInputs fun _ => ())
        (xorEncoding 2 k) 1 :=
  ⟨iswMul_isSNI 2 k, fun h =>
    absurd ((iswMul_fanOut_isProbingSecure_iff 2 k (by omega) hk).mp h) (by omega)⟩

/-- The same instance for the AND gadget with domain-oriented masking on bits. The probe on the
product `a 0 ∧ a 1` has the value `true` only when the secret is `false`. -/
theorem domAnd_fanOut :
    IsSNI (domAnd.toGadget boolInterp) 1 ∧
      ¬ IsProbingSecure ((domAnd.toGadget boolInterp).mapInputs fun _ => ())
        (boolEncoding 2) 1 := by
  refine ⟨domAnd_isSNI, ?_⟩
  refine not_isProbingSecure_of_reach {some (.gate (1 : Fin 8))} (by simp) (s := fun _ => false)
    (s' := fun _ => true) (fun _ _ => true) (fun _ => rfl) (fun _ => false)
    (fun _ => ⟨![true, false], rfl⟩) ?_
  intro x' hx' r' he
  have h₁ : (x' () 0 && x' () 1) = true := he _ (Finset.mem_singleton_self _)
  have h₂ : (x' () 0 ^^ (x' () 1 ^^ false)) = true := hx' ()
  revert h₁ h₂
  cases x' () 0 <;> cases x' () 1 <;> decide

/-! ### Linear gadgets only -/

/-- The output shares of the share-wise XOR. -/
theorem xorGadget_output (n k : ℕ) (x : Fin 2 → Fin n → BitVec k) (ρ : Fin 0 → BitVec k)
    (l : Fin 1) (j : Fin n) :
    ((xorGadget n k).toGadget (wordInterp k)).output x ρ l j = x 0 j ^^^ x 1 j := by
  let s := BuildState.empty (wordSignature k) (2 * n + 0)
  let F := fun j => Word.xor (k := k) (inputCount := 2 * n + 0) (shareId n 0 j) (shareId n 1 j)
  obtain ⟨ys, u, eu, _, _, hlen, hv⟩ := Word.run_mapM s (List.range n) F 1 0
    (fun x j => Word.valAt s x (shareId n 0 j) ^^^ Word.valAt s x (shareId n 1 j)) (by
      intro j hj t i l ht
      let j' : Fin n := ⟨j, List.mem_range.mp hj⟩
      obtain ⟨w, ew, hw, vw⟩ :=
        Word.run_xor t (ISW.valid_share t 0 j') (ISW.valid_share t 1 j')
      refine ⟨_, w, ew, hw, hw.last, fun x => ?_⟩
      rw [vw, ht.old x _ (ISW.valid_share s 0 j'), ht.old x _ (ISW.valid_share s 1 j')]
      rfl)
  have e : (xorGadgetBody n k).run' = ([ys], u) := by
    change ((List.range n).mapM F >>= fun z => pure [z]) s = _
    simp only [BuildM.bind_apply, eu, BuildM.pure_apply]
  have h := Word.output_list e (hlen.trans List.length_range) x ρ l
  rw [hv, ISW.map_range] at h
  refine (congrFun (List.ofFn_injective h) j).trans ?_
  exact congrArg₂ (· ^^^ ·) (Word.valAt_share s x ρ 0 j) (Word.valAt_share s x ρ 1 j)

/-- The share-wise XOR `xorGadget n k`. The index type of the two inputs is `Unit ⊕ Unit`. -/
def xorPair (n k : ℕ) :
    Gadget (Unit ⊕ Unit) (Fin 1) n n (BitVec k) (Fin (xorGadget n k).randCount → BitVec k)
      (Option (Wire (xorGadget n k).inputCount (xorGadget n k).size)) :=
  ((xorGadget n k).toGadget (wordInterp k)).mapInputs ![.inl (), .inr ()]

/-- The share-wise XOR is non-interfering for each order. -/
theorem xorPair_isNI (n k t : ℕ) : IsNI (xorPair n k) t :=
  (xorGadget_isNI n k t).mapInputs_of_injective (by decide)

/-- The share-wise XOR of the first input `a` and of the second input `b` with permuted shares:
output share `j` is `a j ⊕ b (e j)`. This is a sequential composition: first the wires of `a` and
the permutation gadget on `b` in parallel, then the share-wise XOR. -/
def permXor (n k : ℕ) (e : Equiv.Perm (Fin n)) :
    Gadget (Unit ⊕ Unit) (Fin 1) n n (BitVec k)
      ((Unit × Unit) × (Fin (xorGadget n k).randCount → BitVec k))
      ((Unit × Fin n ⊕ Unit × Fin n) ⊕
        Option (Wire (xorGadget n k).inputCount (xorGadget n k).size)) :=
  (xorPair n k).comp ((Gadget.wiring Unit n (BitVec k)).par (permGadget Unit e (BitVec k)))

theorem permXor_output (n k : ℕ) (e : Equiv.Perm (Fin n)) (x : Unit ⊕ Unit → Fin n → BitVec k)
    (r : (Unit × Unit) × (Fin (xorGadget n k).randCount → BitVec k)) (l : Fin 1) (j : Fin n) :
    (permXor n k e).output x r l j = x (.inl ()) j ^^^ x (.inr ()) (e j) :=
  xorGadget_output n k _ r.2 l j

/-- The composition computes the XOR of the two secrets. -/
theorem permXor_implements (n k : ℕ) (e : Equiv.Perm (Fin n)) :
    Implements (permXor n k e) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s (.inl ()) ^^^ s (.inr ())) := by
  intro x r l
  rw [show (permXor n k e).output x r l = fun j => x (.inl ()) j ^^^ (x (.inr ()) ∘ e) j from
    funext (permXor_output n k e x r l)]
  exact (xorSum_xor _ _).trans (congrArg _ (xorSum_comp_equiv _ e))

/-- With two separate input positions, the composition is non-interfering for each order. The
simulator gets a separate set of shares for each input position. The values of the two input
sharings can be equal. -/
theorem permXor_isNI (n k : ℕ) (e : Equiv.Perm (Fin n)) (t : ℕ) : IsNI (permXor n k e) t :=
  (xorPair_isNI n k t).comp_par (isNI_wiring t) (permGadget_isNI e t)

/-- The input shares of the composition are wires. -/
theorem permXor_inputsProbeable (n k : ℕ) (e : Equiv.Perm (Fin n)) :
    (permXor n k e).InputsProbeable
  | .inl i, j => ⟨.inl (.inl (i, j)), fun _ _ => rfl⟩
  | .inr i, j => ⟨.inl (.inr (i, j)), fun _ _ => rfl⟩

/-- **Linear gadgets with the same sharing on the two inputs.** Reverse the sequence of the shares
of the second input, and apply the share-wise XOR. The re-indexing `Gadget.mapInputs` gives the same
sharing to the two inputs. The gadgets are NI for each order (`permGadget_isNI`, `xorPair_isNI`).
The result is `t`-probing secure if and only if `2 * t < n`. The number of shares and the word size
are at least one. The attack uses the output shares `x j ⊕ x (n - 1 - j)`. If `n` is odd, it also
uses the input wire of the middle share. The theorem `permXor_comp_dup_isProbingSecure_iff` has the
copy gadget as an explicit part of the composition. -/
theorem permXor_fanOut_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure ((permXor n k Fin.revPerm).mapInputs fun _ => ()) (xorEncoding n k) t ↔
      2 * t < n := by
  constructor
  · intro h
    by_contra ht
    refine not_isProbingSecure_of_pairs hk hn 0 (· ^^^ ·) ?_ ?_ ?_ (Nat.le_of_not_lt ht) h
    · intro a b hab
      simp only [BitVec.xor_self] at hab
      exact BitVec.xor_eq_zero_iff.mp hab
    · exact fun j _ => ⟨(permXor n k Fin.revPerm).out 0 j, fun x r =>
        permXor_output n k Fin.revPerm (fun _ => x ()) r 0 j⟩
    · exact fun j _ => ⟨.inl (.inl ((), j)), fun _ _ => rfl⟩
  · exact (permXor_isNI n k _ (n - 1)).fanOut_two_isProbingSecure (by simp)

/-- **A composition of three linear gadgets.** Copy a sharing, reverse the sequence of the shares of
one copy, and apply the share-wise XOR. The three gadgets are NI for each order (`isNI_dup`,
`permGadget_isNI`, `xorPair_isNI`). The composition is `t`-probing secure if and only if
`2 * t < n`. -/
theorem permXor_comp_dup_isProbingSecure_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure ((permXor n k Fin.revPerm).comp (Gadget.dup (Unit ⊕ Unit) n (BitVec k)))
      (xorEncoding n k) t ↔ 2 * t < n :=
  (isProbingSecure_comp_dup_iff (permXor_inputsProbeable n k _)).trans
    (permXor_fanOut_isProbingSecure_iff n k hn hk)

/-- The reversal of two shares is the exchange of the two shares. -/
theorem revPerm_two : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := by
  decide

/-- **Instance with two shares, linear.** Copy a sharing, exchange the two shares of one copy, and
apply the share-wise XOR. The copy gadget is an explicit part of the composition. Each of the three
gadgets is NI for each order. The output share 0 is the secret. Thus the result is not 1-probing
secure. -/
theorem swap_two_fanOut (k : ℕ) (hk : 1 ≤ k) :
    (∀ t, IsNI (Gadget.dup (Unit ⊕ Unit) 2 (BitVec k)) t) ∧
      (∀ t, IsNI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec k)) t) ∧
      (∀ t, IsNI (xorPair 2 k) t) ∧
      (∀ x r, ((permXor 2 k (Equiv.swap 0 1)).comp (Gadget.dup (Unit ⊕ Unit) 2 (BitVec k))).output
        x r 0 0 = (xorEncoding 2 k).decode (x ())) ∧
      ¬ IsProbingSecure
        ((permXor 2 k (Equiv.swap 0 1)).comp (Gadget.dup (Unit ⊕ Unit) 2 (BitVec k)))
        (xorEncoding 2 k) 1 := by
  refine ⟨isNI_dup, permGadget_isNI _, xorPair_isNI 2 k, fun x r => ?_, fun h => ?_⟩
  · refine (permXor_output 2 k (Equiv.swap 0 1) (fun _ => x ()) r.2 0 0).trans ?_
    rw [Equiv.swap_apply_left]
    exact (xorSum_two (x ())).symm
  · have h := h.of_comp_dup
    rw [← revPerm_two] at h
    exact absurd ((permXor_fanOut_isProbingSecure_iff 2 k (by omega) hk).mp h) (by omega)

/-! ### The conditions of the composition theorems are necessary -/

/-- **A counterexample to the statement of `IsNI.comp` without the condition `[Unique κ]`.** The
theorem `IsNI.comp` itself is true: it has one sharing between the two gadgets. Here the copy gadget
gives two sharings to the ISW multiplication. The two gadgets are `(n - 1)`-NI, and the composition
is not `t`-NI for `n ≤ 2 * t`, `t < n`, and `k ≥ 1`. For two shares, the order is one. -/
theorem iswMul_comp_dup_not_isNI (n k t : ℕ) (hk : 1 ≤ k) (ht : n ≤ 2 * t) (htn : t < n) :
    IsSNI ((iswMul n k).toGadget (wordInterp k)) (n - 1) ∧
      IsNI (Gadget.dup (Fin 2) n (BitVec k)) (n - 1) ∧
      ¬ IsNI (((iswMul n k).toGadget (wordInterp k)).comp (Gadget.dup (Fin 2) n (BitVec k))) t := by
  refine ⟨iswMul_isSNI n k, isNI_dup _, fun h => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsec := (h.isProbingSecure ((xorEncoding_isPrivate m k).mono (by omega))).of_comp_dup
  have := (iswMul_fanOut_isProbingSecure_iff (m + 1) k (by omega) hk).mp hsec
  omega

/-- **A counterexample to the statement of `IsNI.comp_refresh` with NI in place of SNI.** The
theorem `IsNI.comp_refresh` itself is true: its gadget `Rf` is SNI. Here `Rf` reverses the sequence
of the shares. It is NI for each order. The composition of the theorem with this gadget is not
`t`-NI for `n ≤ 2 * t`, `t < n`, and `k ≥ 1`. -/
theorem comp_refresh_not_isNI_of_isNI (n k t : ℕ) (hk : 1 ≤ k) (ht : n ≤ 2 * t) (htn : t < n) :
    IsNI (xorPair n k) t ∧ IsNI (permGadget Unit (Fin.revPerm (n := n)) (BitVec k)) t ∧
      ¬ IsNI (((xorPair n k).comp ((Gadget.wiring.{0, 0, 0} Unit n (BitVec k)).par
        (permGadget Unit Fin.revPerm (BitVec k)))).mapInputs fun _ => ()) t := by
  refine ⟨xorPair_isNI n k t, permGadget_isNI _ t, fun h => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsec := h.isProbingSecure ((xorEncoding_isPrivate m k).mono (by omega))
  have := (permXor_fanOut_isProbingSecure_iff (m + 1) k (by omega) hk).mp hsec
  omega

end Masking
