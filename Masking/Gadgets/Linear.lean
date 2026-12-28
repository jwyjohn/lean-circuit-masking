/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Circuit.Execution
public import Masking.Security.Relations

/-!
# Share-wise gadgets and refresh gadgets

## Share-wise gadgets

In both gadgets below, gate `j` reads only share `j` of each input and supplies output
position `j`. Both gadgets use `n` gates and no fresh words. They are NI and PINI at
every order. For an affine operation with a constant term, the shares of that term
must decode to the constant.

* `Masking.xorGadget n k`: the XOR of two Boolean sharings.
* `Masking.addGadget n k`: the sum of two arithmetic sharings.

## Refresh gadgets

A refresh gadget gives a new sharing of the same secret.

* `Masking.refreshMasks n k` uses `2 * (n - 1)` XOR gates and `n - 1` random words.
  It is NI and PINI at every order. At positive width it fails SNI at order two
  for three shares. The private lemma covers every `n ≥ 2` at that order.
* `Masking.fullRefresh n k` uses `n * (n - 1)` XOR gates and `n * (n - 1) / 2` random
  words. It is SNI at order `n - 1`.

Build checks, sizes and decoded correctness hold for every share count and width.
Subtraction on natural numbers gives order zero for the full refresh at zero and
one shares. Both refresh circuits have no gates in these cases.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* M. Rivain, E. Prouff, *Provably Secure Higher-Order Masking of AES*, CHES 2010.
* G. Barthe et al., *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Share-wise gadgets -/

/-- The program of the share-wise XOR. -/
def xorGadgetBody (n k : ℕ) : BuildM (wordSignature k) (2 * n + 0) (List (List WireId)) := do
  let outs ← (List.range n).mapM fun j => Word.xor (shareId n 0 j) (shareId n 1 j)
  pure [outs]

/-- The share-wise XOR of two Boolean sharings. -/
def xorGadget (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 0 (xorGadgetBody n k)

/-- The program of the share-wise addition. -/
def addGadgetBody (n k : ℕ) : BuildM (wordSignature k) (2 * n + 0) (List (List WireId)) := do
  let outs ← (List.range n).mapM fun j => Word.add (shareId n 0 j) (shareId n 1 j)
  pure [outs]

/-- The share-wise addition of two arithmetic sharings. -/
def addGadget (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 0 (addGadgetBody n k)

section Locality

open Word

variable {m n k r : ℕ}

private def Depends (j : Fin n)
    (f : (Fin m → Fin n → BitVec k) → (Fin r → BitVec k) → BitVec k) : Prop :=
  ∀ x y, (∀ i, x i j = y i j) → ∀ ρ, f x ρ = f y ρ

private theorem pini_of_gates
    (body : BuildM (wordSignature k) (m * n + r) (List (List WireId)))
    {ys : List WireId} {s : Word.State k (m * n + r)} (e : body.run' = ([ys], s))
    (gates : ∀ a, m * n + r ≤ a → a < m * n + r + s.size →
      ∃ j : Fin n, Depends j (fun x ρ => valAt s (inputs x ρ) a))
    (outs : ∀ (l : Fin 1) (j : Fin n), Depends j (fun x ρ =>
      ((MaskedCircuit.build m n n 1 r body).toGadget (wordInterp k)).output x ρ l j))
    (t : ℕ) :
    IsPINI ((MaskedCircuit.build m n n 1 r body).toGadget (wordInterp k)) t := by
  let c := MaskedCircuit.build m n n 1 r body
  let G := c.toGadget (wordInterp k)
  by_cases hn : n = 0
  · intro P A _
    refine ⟨∅, Nat.zero_le _, simulatable_of_pointwise ?_⟩
    intro x y _ ρ
    have h : x = y := funext fun _ => funext fun j => False.elim
      (Nat.not_lt_zero _ (hn ▸ j.isLt : j.val < 0))
    rw [h]
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hw : ∀ w, ∃ j : Fin n, Depends j (G.wire w) := by
    rintro (_ | (i | i))
    · exact ⟨j₀, fun _ _ _ _ => rfl⟩
    · cases ha : c.src i with
      | inl p =>
        refine ⟨p.2, fun x y h ρ => ?_⟩
        exact (c.toGadget_wire_input_share _ x ρ i p ha).trans
          ((h p.1).trans (c.toGadget_wire_input_share _ y ρ i p ha).symm)
      | inr q =>
        refine ⟨j₀, fun x y _ ρ => ?_⟩
        exact (c.toGadget_wire_input_rand _ x ρ i q ha).trans
          (c.toGadget_wire_input_rand _ y ρ i q ha).symm
    · have hs : c.size = s.size := congrArg (fun p => p.2.size) e
      obtain ⟨j,hj⟩ := gates (m * n + r + i.val) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hs ▸ i.isLt) _)
      have hval (x : Fin m → Fin n → BitVec k) (ρ : Fin r → BitVec k) :
          G.wire (some (.gate i)) x ρ = valAt s (inputs x ρ) (m * n + r + i.val) := by
        have he := wire_val (o := n) body x ρ (Wire.toId (Wire.gate (inputCount := m * n + r)
          (show Fin body.run'.2.size from i)))
        rw [resolve_toId] at he
        exact he.trans (by change valAt body.run'.2 _ (m * n + r + i.val) = _; rw [e])
      exact ⟨j, fun x y h ρ => (hval x ρ).trans ((hj x y h ρ).trans (hval y ρ).symm)⟩
  choose idx hidx using hw
  intro P A _
  refine ⟨P.image idx, Finset.card_image_le, simulatable_of_pointwise ?_⟩
  intro x y h ρ
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact hidx w.val x y (fun i => h i _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hw))) ρ
  · obtain ⟨⟨l,j⟩, hj, he⟩ := Finset.mem_image.mp hw
    change G.wire w.val x ρ = G.wire w.val y ρ
    rw [← he]
    exact outs l j x y (fun i => h i _ (Finset.mem_union_left _
      (Finset.mem_product.mp hj).2)) ρ

private structure Sharewise (body : BuildM (wordSignature k) (2 * n + 0) (List (List WireId)))
    (f : BitVec k → BitVec k → BitVec k) : Prop where
  ok : MaskedCircuit.buildOk 2 n n 1 0 body = true
  size : (MaskedCircuit.build 2 n n 1 0 body).size = n
  output : ∀ x ρ l, ((MaskedCircuit.build 2 n n 1 0 body).toGadget (wordInterp k)).output x ρ l =
    fun j => f (x 0 j) (x 1 j)
  pini : ∀ t, IsPINI ((MaskedCircuit.build 2 n n 1 0 body).toGadget (wordInterp k)) t

private theorem sharewise_run (n k d : ℕ) (f : BitVec k → BitVec k → BitVec k)
    (op : WireId → WireId → BuildM (wordSignature k) (2 * n + 0) WireId)
    (hop : ∀ (s : Word.State k (2 * n + 0)) a b, a < 2*n + 0 + s.size →
      b < 2*n + 0 + s.size → ∃ u, op a b s = (2*n + 0 + s.size, u) ∧ Step s u 1 0 d ∧
        ∀ x, valAt u x (2*n + 0 + s.size) = f (valAt s x a) (valAt s x b)) :
    Sharewise (n := n) (do
      let ys ← (List.range n).mapM fun j => op (shareId n 0 j) (shareId n 1 j)
      pure [ys]) f := by
  let s := BuildState.empty (wordSignature k) (2*n + 0)
  let F := fun j => op (shareId n 0 j) (shareId n 1 j)
  let body := do
    let ys ← (List.range n).mapM F
    pure [ys]
  have run (j : ℕ) (hj : j ∈ List.range n) (u : Word.State k (2*n + 0)) :=
    hop u (shareId n 0 j) (shareId n 1 j)
      (valid_shares u 0 (by decide) _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
      (valid_shares u 1 (by decide) _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
  let v := fun x j => f (valAt s x (shareId n 0 j)) (valAt s x (shareId n 1 j))
  obtain ⟨ys,u,eu,hu,hy,hlen,hv⟩ := run_mapM s (List.range n) F 1 d v (by
    intro j hj t i l ht
    obtain ⟨w,ew,hw,vw⟩ := run j hj t
    refine ⟨_, w, ew, hw, hw.last, fun x => ?_⟩
    rw [vw, ht.old x _ (valid_shares s 0 (by decide) _ (List.mem_map.mpr ⟨j,hj,rfl⟩)),
      ht.old x _ (valid_shares s 1 (by decide) _ (List.mem_map.mpr ⟨j,hj,rfl⟩))])
  have e : body.run' = ([ys], u) := by
    change ((List.range n).mapM F >>= fun z => pure [z]) s = _
    simp only [BuildM.bind_apply, eu, BuildM.pure_apply]
  have len : ys.length = n := hlen.trans List.length_range
  have sz : u.size = n := by simpa [s, BuildState.empty] using hu.size
  have out (x : Fin 2 → Fin n → BitVec k) (ρ : Fin 0 → BitVec k) (l : Fin 1) :
      ((MaskedCircuit.build 2 n n 1 0 body).toGadget (wordInterp k)).output x ρ l =
      fun j => f (x 0 j) (x 1 j) := by
    apply List.ofFn_injective
    rw [output_list e len, hv]
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    let i : Fin n := ⟨j, by simpa using hj⟩
    exact congrArg₂ f (valAt_share s x ρ 0 i) (valAt_share s x ρ 1 i)
  refine ⟨buildOk_single e hu.ok hu.rand hy len, ?_, out, ?_⟩
  · change body.run'.2.size = n
    rw [e]
    exact sz
  · apply pini_of_gates body e
    · have ids := BuildM.mapM_ids F (List.range n) s (by
        intro j hj t
        obtain ⟨w,ew,hw,_⟩ := run j hj t
        unfold F
        rw [ew]
        exact ⟨rfl, hw.size⟩)
      rw [eu, List.length_range] at ids
      change ys = (List.range n).map (2*n + 0 + ·) at ids
      intro a ha hb
      let j : Fin n := ⟨a - (2*n + 0), Nat.sub_lt_iff_lt_add ha |>.mpr
        (by rw [Nat.add_comm n]; rw [sz] at hb; exact hb)⟩
      have hj : j.val < ys.length := len.symm ▸ j.isLt
      have hj' : ys[j.val] = a := by
        simp only [ids, List.getElem_map, List.getElem_range]
        exact Nat.add_sub_of_le ha
      have get (x : Fin 2 → Fin n → BitVec k) (ρ : Fin 0 → BitVec k) :
          valAt u (inputs x ρ) a = f (x 0 j) (x 1 j) := by
        have eq := output_list e len x ρ 0
        rw [out] at eq
        have h := congrArg (fun zs => zs[j.val]?) eq
        simpa [List.getElem?_ofFn, j.isLt, List.getElem?_eq_getElem hj, hj'] using h.symm
      refine ⟨j, fun x y h ρ => ?_⟩
      simp only [get, h]
    · intro l j x y h ρ
      exact (congrFun (out x ρ l) j).trans ((congrArg₂ f (h 0) (h 1)).trans
        (congrFun (out y ρ l) j).symm)

private theorem xor_spec (n k : ℕ) : Sharewise (n := n) (xorGadgetBody n k) (· ^^^ ·) :=
  sharewise_run n k 0 _ Word.xor fun s _ _ => run_xor s

private theorem add_spec (n k : ℕ) : Sharewise (n := n) (addGadgetBody n k) (· + ·) :=
  sharewise_run n k 1 _ Word.add fun s _ _ => run_add s

end Locality

theorem xorGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (xorGadgetBody n k) = true := by
  exact (xor_spec n k).ok

theorem xorGadget_size (n k : ℕ) : (xorGadget n k).size = n := by
  exact (xor_spec n k).size

theorem xorGadget_implements (n k : ℕ) :
    Implements ((xorGadget n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 ^^^ s 1) := by
  unfold xorGadget
  intro x ρ l
  rw [(xor_spec n k).output]
  exact xorSum_xor _ _

/-- The share-wise XOR is NI for each order. -/
theorem xorGadget_isNI (n k t : ℕ) : IsNI ((xorGadget n k).toGadget (wordInterp k)) t := by
  exact ((xor_spec n k).pini t).isNI

/-- The share-wise XOR is PINI for each order. -/
theorem xorGadget_isPINI (n k t : ℕ) : IsPINI ((xorGadget n k).toGadget (wordInterp k)) t := by
  exact (xor_spec n k).pini t

/-- For inputs that agree on the simulator's shares, each tape for the first input
has a matching tape for the second input with the same probed values. -/
private theorem exists_rand_of_simulatable {ι κ V R W : Type*} {nI nO : ℕ} [Fintype R]
    [DecidableEq V] {G : Gadget ι κ nI nO V R W} {P : Finset W} {S : ι → Finset (Fin nI)}
    (h : Simulatable (G.obs P) S) {x x' : ι → Fin nI → V} (hx : AgreeOn S x x') (r : R) :
    ∃ r', ∀ w ∈ P, G.wire w x' r' = G.wire w x r := by
  obtain ⟨e, he⟩ := (h x x' hx).exists_equiv
  exact ⟨e r, fun w hw => congrFun (he r) ⟨w, hw⟩⟩

private theorem one_ne_zero_word {k : ℕ} (hk : 1 ≤ k) : (1 : BitVec k) ≠ 0 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

/-- With a positive share count and positive width, share-wise XOR fails SNI at order one. -/
theorem xorGadget_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((xorGadget n k).toGadget (wordInterp k)) 1 := by
  intro h
  let G := (xorGadget n k).toGadget (wordInterp k)
  let j : Fin n := ⟨0, hn⟩
  obtain ⟨S, hS, hsim⟩ := h ∅ {(0, j)} (by simp)
  have hx : AgreeOn S (fun _ _ => (0 : BitVec k)) (fun i _ => if i = 0 then 1 else 0) := by
    intro i l hl
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hS i))] at hl
    simp at hl
  obtain ⟨ρ, hρ⟩ := exists_rand_of_simulatable hsim hx (fun _ => 0)
  have e : G.output (fun i _ => if i = 0 then 1 else 0) ρ 0 j =
      G.output (fun _ _ => 0) (fun _ => 0) 0 j :=
    hρ (G.out 0 j) (by simp [G, Gadget.outWires])
  have out (x : Fin 2 → Fin n → BitVec k) (σ : Fin 0 → BitVec k) :
      G.output x σ 0 j = x 0 j ^^^ x 1 j := congrFun ((xor_spec n k).output x σ 0) j
  have e := (out _ ρ).symm.trans (e.trans (out _ _))
  exact one_ne_zero_word hk (by simpa using e)

theorem addGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (addGadgetBody n k) = true := by
  exact (add_spec n k).ok

theorem addGadget_size (n k : ℕ) : (addGadget n k).size = n := by
  exact (add_spec n k).size

theorem addGadget_implements (n k : ℕ) :
    Implements ((addGadget n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (addEncoding n (BitVec k)) (fun s _ => s 0 + s 1) := by
  unfold addGadget
  intro x ρ l
  rw [(add_spec n k).output]
  simp [addEncoding, Finset.sum_add_distrib]

/-- The share-wise addition is NI for each order. -/
theorem addGadget_isNI (n k t : ℕ) : IsNI ((addGadget n k).toGadget (wordInterp k)) t := by
  exact ((add_spec n k).pini t).isNI

/-- The share-wise addition is PINI for each order. -/
theorem addGadget_isPINI (n k t : ℕ) : IsPINI ((addGadget n k).toGadget (wordInterp k)) t := by
  exact (add_spec n k).pini t

/-! ### RefreshMasks -/

section Refresh

variable {k inputCount : ℕ}

/-- Refresh a list of wires. Each wire but the last gets a new random value.
The last wire collects all the random values.
The result has the new wires in the same sequence. -/
def refreshLastM (base : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  match xs.getLast? with
  | none => pure []
  | some last => do
      let step := fun (acc : List WireId × WireId) (x : WireId) => do
        let r ← freshRand base
        let y ← Word.xor x r
        let a ← Word.xor acc.2 r
        pure (acc.1 ++ [y], a)
      let res ← xs.dropLast.foldlM step ([], last)
      pure (res.1 ++ [res.2])

/-- Refresh a list of wires. Each wire but the first gets a new random value.
The first wire collects all the random values.
The result has the new wires in the same sequence. -/
def refreshFirstM (base : ℕ) :
    List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [] => pure []
  | x :: rest => do
      let step := fun (acc : WireId × List WireId) (y : WireId) => do
        let r ← freshRand base
        let y' ← Word.xor y r
        let a ← Word.xor acc.1 r
        pure (a, acc.2 ++ [y'])
      let res ← rest.foldlM step (x, [])
      pure (res.1 :: res.2)

end Refresh

open Word

/-- Given two valid operands and a valid random port, one mask updates two wires.
The two new wires cover all gates of the step. -/
theorem run_maskPair {k N : ℕ} (s : Word.State k N) {base a b : ℕ}
    (hr : base + s.nextRand < N) (ha : a < N + s.size) (hb : b < N + s.size) :
    ∃ u v t y z, freshRand base s = (base + s.nextRand,u) ∧
      Word.xor a (base + s.nextRand) u = (y,v) ∧ Word.xor b (base + s.nextRand) v = (z,t) ∧
      Step s t 2 1 0 ∧ y < N + t.size ∧ z < N + t.size ∧
      (∀ i, N + s.size ≤ i → i < N + t.size → i = y ∨ i = z) ∧
      ∀ x, valAt t x y = valAt s x a ^^^ valAt s x (base + s.nextRand) ∧
        valAt t x z = valAt s x b ^^^ valAt s x (base + s.nextRand) := by
  have hr' := Nat.lt_of_lt_of_le hr (Nat.le_add_right N s.size)
  obtain ⟨u, eu, hu⟩ := run_rand s base
  obtain ⟨v, ev, hv, vv⟩ := run_xor u (hu.valid ha) (hu.valid hr')
  obtain ⟨t, et, ht, vt⟩ := run_xor v ((hu.trans hv).valid hb) ((hu.trans hv).valid hr')
  refine ⟨u,v,t,_,_,eu,ev,et,(hu.trans hv).trans ht,ht.valid hv.last,ht.last,?_,?_⟩
  · intro i hi hi'
    rw [ht.size, hv.size, hu.size] at hi'
    rw [hv.size, hu.size]
    omega
  · intro x
    rw [ht.old _ _ hv.last, vv, vt, hu.old _ _ ha, hu.old _ _ hr',
      (hu.trans hv).old _ _ hb, (hu.trans hv).old _ _ hr']
    exact ⟨rfl,rfl⟩

/-- The program of `RefreshMasks`: the last share collects the random values. -/
def refreshMasksBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + (n - 1)) (List (List WireId)) := do
  let ys ← refreshLastM (randId 1 n 0) (shareIds n 0)
  pure [ys]

/-- The gadget `RefreshMasks` with `n` shares and `n - 1` random values. -/
def refreshMasks (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n - 1) (refreshMasksBody n k)

section RefreshProof

variable {k n : ℕ}

private abbrev refreshN (n : ℕ) := 1 * (n + 1) + n

private def refreshStep (n k : ℕ) (p : List WireId × WireId) (a : WireId) :
    BuildM (wordSignature k) (refreshN n) (List WireId × WireId) := do
  let r ← freshRand (randId 1 (n + 1) 0)
  let y ← Word.xor a r
  let z ← Word.xor p.2 r
  pure (p.1 ++ [y], z)

private def prefixXor (ρ : Fin n → BitVec k) (l : ℕ) :=
  ((List.ofFn ρ).take l).foldr (· ^^^ ·) 0

private theorem prefixXor_succ (ρ : Fin n → BitVec k) (l : ℕ) (hl : l < n) :
    prefixXor ρ (l+1) = prefixXor ρ l ^^^ ρ ⟨l,hl⟩ := by
  have aux (xs : List (BitVec k)) (b : BitVec k) :
      xs.foldr (· ^^^ ·) b = xs.foldr (· ^^^ ·) 0 ^^^ b := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.foldr_cons, ih, BitVec.xor_assoc]
  unfold prefixXor
  rw [List.take_succ_eq_append_getElem (by simpa), List.foldr_append]
  simp [List.getElem_ofFn]
  exact aux _ _

private structure RefreshInv (l : ℕ) (p : List WireId × WireId)
    (s : Word.State k (refreshN n)) : Prop where
  ok : s.ok = true
  size : s.size = 2*l
  rand : s.nextRand = l
  valid : Valid s p.1
  last : p.2 < refreshN n + s.size
  gates : ∀ a, refreshN n ≤ a → a < refreshN n + s.size →
    ∃ j : Fin (n+1), Depends j (fun (x : Fin 1 → Fin (n+1) → BitVec k) (ρ : Fin n → BitVec k) =>
      valAt s (inputs x ρ) a)
  values : ∀ (x : Fin 1 → Fin (n+1) → BitVec k) (ρ : Fin n → BitVec k),
    p.1.map (valAt s (inputs x ρ)) =
      (List.ofFn fun j : Fin n => x 0 j.castSucc ^^^ ρ j).take l ∧
    valAt s (inputs x ρ) p.2 = x 0 (Fin.last n) ^^^ prefixXor ρ l

private theorem refresh_step {l : ℕ} (hl : l < n) (p : List WireId × WireId)
    (s : Word.State k (refreshN n)) (h : RefreshInv l p s) :
    RefreshInv (n := n) (l+1) (refreshStep n k p l s).1 (refreshStep n k p l s).2 := by
  let j : Fin n := ⟨l,hl⟩
  have hr : randId 1 (n+1) 0 + s.nextRand < refreshN n := by
    rw [h.rand]
    exact Nat.add_lt_add_left hl _
  have ha : l < refreshN n + s.size := by unfold refreshN; omega
  obtain ⟨u,v,t,y,z,eu,ev,et,ht,hy,hz,hcover,he⟩ := run_maskPair s hr ha h.last
  have vals (x : Fin 1 → Fin (n+1) → BitVec k) (ρ : Fin n → BitVec k) :
      valAt t (inputs x ρ) y = x 0 j.castSucc ^^^ ρ j ∧
      valAt t (inputs x ρ) z = x 0 (Fin.last n) ^^^ prefixXor ρ (l+1) := by
    have e1 : valAt s (inputs x ρ) l = x 0 j.castSucc := by
      simpa [shareId, j] using valAt_share s x ρ 0 j.castSucc
    have e2 : valAt s (inputs x ρ) (randId 1 (n+1) 0 + s.nextRand) = ρ j := by
      rw [h.rand]
      exact valAt_rand s x ρ j
    rw [(he _).1, (he _).2, e1, e2, (h.values x ρ).2, prefixXor_succ ρ l hl, BitVec.xor_assoc]
    exact ⟨rfl, rfl⟩
  simp only [refreshStep, BuildM.bind_apply, BuildM.pure_apply, eu, ev, et]
  refine ⟨ht.ok.trans h.ok, by rw [ht.size,h.size,Nat.mul_succ], by rw [ht.rand,h.rand],
    ?_, hz, ?_, ?_⟩
  · intro a ha'
    rcases List.mem_append.mp ha' with hm | hm
    · exact ht.keep h.valid _ hm
    · simpa only [List.mem_singleton.mp hm] using hy
  · intro a ha' ha''
    by_cases old : a < refreshN n + s.size
    · obtain ⟨i,hi⟩ := h.gates a ha' old
      refine ⟨i, fun x x' hxx ρ => ?_⟩
      exact (ht.old _ _ old).trans ((hi x x' hxx ρ).trans (ht.old _ _ old).symm)
    rcases hcover a (Nat.le_of_not_gt old) ha'' with rfl | rfl
    · refine ⟨j.castSucc, fun x x' hxx ρ => ?_⟩
      simp only [(vals x ρ).1, (vals x' ρ).1, hxx]
    · refine ⟨Fin.last n, fun x x' hxx ρ => ?_⟩
      simp only [(vals x ρ).2, (vals x' ρ).2, hxx]
  · intro x ρ
    refine ⟨?_, (vals x ρ).2⟩
    simp only [List.map_append, ht.map h.valid, (h.values x ρ).1, List.map_singleton,
      (vals x ρ).1]
    rw [List.take_succ_eq_append_getElem (by simpa), List.getElem_ofFn]

private theorem refresh_run (n k : ℕ) :
    ∃ p s, (refreshMasksBody (n+1) k).run' = ([p.1 ++ [p.2]], s) ∧
      RefreshInv (n := n) n p s := by
  let s := BuildState.empty (wordSignature k) (refreshN n)
  let p : List WireId × WireId := ([], n)
  let res := (List.range n).foldlM (refreshStep n k) p s
  have init : RefreshInv (n := n) 0 p s := by
    refine ⟨rfl, rfl, rfl, by simp [Valid,p], ?_, ?_, ?_⟩
    · simp [p,s,BuildState.empty,refreshN]
    · intro a ha hb
      exact False.elim ((Nat.not_lt.mpr ha) hb)
    · intro x ρ
      simpa [p, prefixXor, shareId] using valAt_share s x ρ 0 (Fin.last n)
  have inv : RefreshInv (n := n) n res.1 res.2 := by
    have h := BuildM.foldlM_inv (refreshStep n k)
      (fun xs => RefreshInv (n := n) (k := k) xs.length) (List.range n) p s init (by
        intro ys a zs q u h hq
        have hl : ys.length < n := by
          have he := congrArg List.length h
          simp only [List.length_range, List.length_append, List.length_cons] at he
          omega
        have he := congrArg (fun xs => xs[ys.length]?) h
        simp [List.getElem?_eq_getElem
          (show ys.length < (List.range n).length by simpa)] at he
        subst a
        rw [List.length_append, List.length_singleton]
        exact refresh_step hl q u hq)
    rw [List.length_range] at h
    exact h
  refine ⟨res.1, res.2, ?_, inv⟩
  have ids : shareIds (n+1) 0 = List.range n ++ [n] := by
    simp [shareIds, show shareId (n+1) 0 = id by funext i; simp [shareId], List.range_succ]
  unfold refreshMasksBody
  rw [ids, refreshLastM, List.getLast?_concat]
  simp only [List.dropLast_concat]
  rfl

private theorem refresh_valid {p : List WireId × WireId} {s : Word.State k (refreshN n)}
    (h : RefreshInv (n := n) n p s) :
    Valid s (p.1 ++ [p.2]) ∧ (p.1 ++ [p.2]).length = n+1 := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact h.valid _ hm
    · rw [List.mem_singleton.mp hm]
      exact h.last
  · have hl := congrArg List.length ((h.values 0 0).1)
    simp at hl
    simp [hl]

private theorem refresh_output (x : Fin 1 → Fin (n+1) → BitVec k)
    (ρ : Fin n → BitVec k) (l : Fin 1) :
    ((refreshMasks (n+1) k).toGadget (wordInterp k)).output x ρ l =
      fun j => x 0 j ^^^ (Fin.snoc ρ (xorSum ρ) : Fin (n+1) → BitVec k) j := by
  obtain ⟨p,s,e,h⟩ := refresh_run n k
  apply List.ofFn_injective
  refine (output_list e (refresh_valid h).2 x ρ l).trans ?_
  rw [List.map_append, List.map_singleton, (h.values x ρ).1, (h.values x ρ).2,
    List.ofFn_succ_last (f := fun j => x 0 j ^^^
      (Fin.snoc ρ (xorSum ρ) : Fin (n+1) → BitVec k) j)]
  simp [prefixXor, xorSum, List.take_of_length_le (show (List.ofFn ρ).length ≤ n by simp)]

private theorem refresh_pini (n k t : ℕ) :
    IsPINI ((refreshMasks n k).toGadget (wordInterp k)) t := by
  cases n with
  | zero =>
    intro P A _
    refine ⟨∅, Nat.zero_le _, simulatable_of_pointwise ?_⟩
    intro x y _ ρ
    rw [show x = y from Subsingleton.elim _ _]
  | succ n =>
    obtain ⟨p,s,e,h⟩ := refresh_run n k
    refine pini_of_gates _ e h.gates ?_ t
    intro l j x y hxy ρ
    exact (congrFun (refresh_output x ρ l) j).trans
      ((congrArg (· ^^^ _) (hxy 0)).trans (congrFun (refresh_output y ρ l) j).symm)

end RefreshProof

theorem refreshMasks_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n - 1) (refreshMasksBody n k) = true := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨p,s,e,h⟩ := refresh_run n k
    exact buildOk_single e h.ok h.rand (refresh_valid h).1 (refresh_valid h).2

/-- The cost is `2 * (n - 1)` gates. -/
theorem refreshMasks_size (n k : ℕ) : (refreshMasks n k).size = 2 * (n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨p,s,e,h⟩ := refresh_run n k
    change (refreshMasksBody (n+1) k).run'.2.size = _
    rw [e]
    exact h.size

/-- Correctness: the refresh keeps the secret. -/
theorem refreshMasks_implements (n k : ℕ) :
    Implements ((refreshMasks n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s) := by
  cases n with
  | zero => simp [Implements, xorEncoding]
  | succ n =>
    intro x ρ l
    change Fin n → BitVec k at ρ
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    refine (congrArg xorSum (refresh_output x ρ 0)).trans ?_
    rw [xorSum_xor, xorSum_castSucc (Fin.snoc ρ (xorSum ρ))]
    simp [xorEncoding]

/-- `RefreshMasks` is NI for each order. -/
theorem refreshMasks_isNI (n k t : ℕ) :
    IsNI ((refreshMasks n k).toGadget (wordInterp k)) t := by
  exact (refresh_pini n k t).isNI

/-- `RefreshMasks` is PINI for each order. -/
theorem refreshMasks_isPINI (n k t : ℕ) :
    IsPINI ((refreshMasks n k).toGadget (wordInterp k)) t := by
  exact refresh_pini n k t

/-- With fixed inputs, the refresh samples each sharing exactly once. -/
private noncomputable def refreshEquiv {n k : ℕ} (x : Fin 1 → Fin (n+1) → BitVec k) :
    (Fin n → BitVec k) ≃ (xorEncoding (n+1) k).Sharing (xorSum (x 0)) :=
  Equiv.ofBijective (fun ρ => ⟨((refreshMasks (n+1) k).toGadget (wordInterp k)).output x ρ 0,
    refreshMasks_implements (n+1) k x ρ 0⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, (Fintype.card_congr (xorSharingEquiv n k _)).symm⟩
    intro ρ σ h
    funext i
    have e := congrFun (congrArg Subtype.val h) i.castSucc
    simpa [refresh_output] using e)

/-- Each set of at most `n - 1` output shares of `RefreshMasks` has the same joint
distribution for every fixed input tuple. For `n ≤ 1` only the empty set qualifies. -/
theorem refreshMasks_outputs_simulatable (n k : ℕ) (O : Finset (Fin 1 × Fin n))
    (hO : O.card ≤ n - 1) :
    Simulatable
      (((refreshMasks n k).toGadget (wordInterp k)).obs
        (((refreshMasks n k).toGadget (wordInterp k)).outWires O))
      (fun _ => ∅) := by
  cases n with
  | zero =>
    intro x y _
    rw [show x = y from Subsingleton.elim _ _]
  | succ n =>
    intro x y _
    let T := O.image Prod.snd
    have ht : T.card ≤ n := Finset.card_image_le.trans hO
    let obs (z : Fin 1 → Fin (n+1) → BitVec k)
        (p : (xorEncoding (n+1) k).Sharing (xorSum (z 0))) := T.restrict p.val
    have nx : Nonempty ((xorEncoding (n+1) k).Sharing (xorSum (x 0))) := ⟨refreshEquiv x 0⟩
    have ny : Nonempty ((xorEncoding (n+1) k).Sharing (xorSum (y 0))) := ⟨refreshEquiv y 0⟩
    have d : SameDist (obs x) (obs y) := xorEncoding_isPrivate n k T ht _ _
    obtain ⟨e,he⟩ := ((sameDist_comp_equiv (refreshEquiv x) (obs x)).trans
      (d.trans (sameDist_comp_equiv (refreshEquiv y) (obs y)).symm)).exists_equiv
    apply sameDist_of_equiv e
    intro ρ
    funext w
    obtain ⟨⟨l,j⟩,ho,hw⟩ := Finset.mem_image.mp w.property
    have hj : j ∈ T := Finset.mem_image_of_mem Prod.snd ho
    rw [Subsingleton.elim l 0] at hw
    have h := congrFun (he ρ) ⟨j,hj⟩
    simp only [Gadget.obs, ← hw]
    exact h

/-- A set with at most one element does not contain two different elements. -/
private theorem not_mem_or_of_card_le_one {α : Type*} {B : Finset α} (hB : B.card ≤ 1)
    {a b : α} (hab : a ≠ b) : a ∉ B ∨ b ∉ B := by
  by_contra h
  push Not at h
  exact hab (Finset.card_le_one.mp hB a h.1 b h.2)

/-- The wire of the last share after the first mask. -/
private theorem refreshMasks_first_mask (n k : ℕ) :
    ∃ w, ∀ (x : Fin 1 → Fin (n+2) → BitVec k) (ρ : Fin (n+1) → BitVec k),
      ((refreshMasks (n+2) k).toGadget (wordInterp k)).wire w x ρ =
        x 0 (Fin.last (n+1)) ^^^ ρ 0 := by
  let s := BuildState.empty (wordSignature k) (refreshN (n+1))
  let p : List WireId × WireId := ([], n+1)
  let res := (List.range (n+1)).foldlM (refreshStep (n+1) k) p s
  let First := fun (l : ℕ) (u : Word.State k (refreshN (n+1))) => 0 < l →
    ∃ a, a < refreshN (n+1) + u.size ∧
      ∀ (x : Fin 1 → Fin (n+2) → BitVec k) (ρ : Fin (n+1) → BitVec k),
        valAt u (inputs x ρ) a = x 0 (Fin.last (n+1)) ^^^ ρ 0
  have init : RefreshInv (n := n+1) 0 p s := by
    refine ⟨rfl, rfl, rfl, by simp [Valid,p], ?_, ?_, ?_⟩
    · simp [p,s,BuildState.empty,refreshN]
    · intro a ha hb
      exact False.elim ((Nat.not_lt.mpr ha) hb)
    · intro x ρ
      simpa [p, prefixXor, shareId] using valAt_share s x ρ 0 (Fin.last (n+1))
  have inv : RefreshInv (n := n+1) (List.range (n+1)).length res.1 res.2 ∧
      First (List.range (n+1)).length res.2 := by
    refine BuildM.foldlM_inv (refreshStep (n+1) k)
      (fun xs q u => RefreshInv (n := n+1) (k := k) xs.length q u ∧ First xs.length u)
      (List.range (n+1)) p s ⟨init, fun h => absurd h (Nat.lt_irrefl 0)⟩ ?_
    intro ys a zs q u h hq
    have hl : ys.length < n+1 := by
      have he := congrArg List.length h
      simp only [List.length_range, List.length_append, List.length_cons] at he
      omega
    have he := congrArg (fun xs => xs[ys.length]?) h
    simp [List.getElem?_eq_getElem
      (show ys.length < (List.range (n+1)).length by simpa using Nat.le_of_lt_succ hl)] at he
    subst a
    rw [List.length_append, List.length_singleton]
    have next := refresh_step hl q u hq.1
    refine ⟨next, fun _ => ?_⟩
    by_cases h0 : ys.length = 0
    · refine ⟨_, next.last, fun x ρ => ?_⟩
      rw [(next.values x ρ).2, h0, prefixXor_succ ρ 0 (Nat.succ_pos n)]
      simp [prefixXor]
    · obtain ⟨a, ha, hv⟩ := hq.2 (Nat.pos_of_ne_zero h0)
      have hr : randId 1 (n+2) 0 + u.nextRand < refreshN (n+1) := by
        rw [hq.1.rand]
        exact Nat.add_lt_add_left hl _
      have hs : ys.length < refreshN (n+1) + u.size := by unfold refreshN; omega
      obtain ⟨u', v, t, y, z, eu, ev, et, ht, _⟩ := run_maskPair u hr hs hq.1.last
      simp only [refreshStep, BuildM.bind_apply, BuildM.pure_apply, eu, ev, et]
      exact ⟨a, ht.valid ha, fun x ρ => (ht.old _ _ ha).trans (hv x ρ)⟩
  obtain ⟨a, _, hv⟩ := inv.2 (by simp)
  have e : (refreshMasksBody (n+2) k).run'.2 = res.2 := by
    have ids : shareIds (n+2) 0 = List.range (n+1) ++ [n+1] := by
      simp [shareIds, show shareId (n+2) 0 = id by funext i; simp [shareId], List.range_succ]
    unfold refreshMasksBody
    rw [ids, refreshLastM, List.getLast?_concat]
    simp only [List.dropLast_concat]
    rfl
  refine ⟨resolve (refreshN (n+1)) (refreshMasksBody (n+2) k).run'.2.size a, fun x ρ => ?_⟩
  refine (wire_val (o := n+2) (refreshMasksBody (n+2) k) x ρ a).trans ?_
  rw [e]
  exact hv x ρ

/-- A gadget with an internal wire `x b ⊕ ρ q` and an output share `a` with the value
`x a ⊕ ρ q`, `a ≠ b`, is not SNI for the order two. -/
private theorem not_isSNI_two_of_mask {n r k : ℕ} {W : Type*} [DecidableEq W] (hk : 1 ≤ k)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) (Fin r → BitVec k) W} {a b : Fin n}
    (hab : a ≠ b) (q : Fin r) (w : W) (hw : ∀ x ρ, G.wire w x ρ = x 0 b ^^^ ρ q)
    (ho : ∀ x ρ, G.wire (G.out 0 a) x ρ = x 0 a ^^^ ρ q) : ¬ IsSNI G 2 := by
  intro h
  obtain ⟨S, hS, hsim⟩ := h {w} {(0, a)} (by simp)
  have key (m : Fin n) (hm : m ∉ S 0) (hm' : m = a ∨ m = b) : False := by
    have hx : AgreeOn S (fun _ _ => (0 : BitVec k)) (fun _ j => if j = m then 1 else 0) := by
      intro i j hj
      rw [Subsingleton.elim i 0] at hj
      have : j ≠ m := fun e => hm (e ▸ hj)
      simp [this]
    obtain ⟨ρ, hρ⟩ := exists_rand_of_simulatable hsim hx (fun _ => 0)
    have e₁ := hρ w (by simp)
    have e₂ := hρ (G.out 0 a) (by simp [Gadget.outWires])
    rw [hw, hw] at e₁
    rw [ho, ho] at e₂
    rcases hm' with rfl | rfl
    · have e₁ : ρ q = 0 := by simpa [hab.symm] using e₁
      exact one_ne_zero_word hk (by simpa [e₁] using e₂)
    · have e₂ : ρ q = 0 := by simpa [hab] using e₂
      exact one_ne_zero_word hk (by simpa [e₂] using e₁)
  rcases not_mem_or_of_card_le_one (hS 0) hab with hm | hm
  · exact key a hm (.inl rfl)
  · exact key b hm (.inr rfl)

private theorem refreshMasks_not_isSNI_two (n k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((refreshMasks (n+2) k).toGadget (wordInterp k)) 2 := by
  obtain ⟨w, hw⟩ := refreshMasks_first_mask n k
  refine not_isSNI_two_of_mask hk (a := 0) (b := Fin.last (n+1)) (Fin.last_pos).ne
    (0 : Fin (n+1)) w hw (fun x ρ => (congrFun (refresh_output x ρ 0) 0).trans ?_)
  exact congrArg (x 0 0 ^^^ ·)
    (Fin.snoc_castSucc (α := fun _ => BitVec k) (xorSum ρ) ρ (0 : Fin (n+1)))

/-- At positive width, `RefreshMasks` with three shares fails SNI at order two. -/
theorem refreshMasks_three_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((refreshMasks 3 k).toGadget (wordInterp k)) 2 := by
  exact refreshMasks_not_isSNI_two 1 k hk

/-! ### The full refresh -/

section FullRefresh

variable {k inputCount : ℕ}

/-- Add one random value to the wire at position `i` and to each later wire in turn.
This is the inner loop of the full refresh. -/
def fullRefreshInnerM (base : ℕ) (i : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, ys => pure ys
  | m + 1, ys => do
      -- The inner loop index is `j = ys.length - (m + 1)`.
      let j := ys.length - (m + 1)
      let r ← freshRand base
      let yi ← getWire ys i
      let yi' ← Word.xor yi r
      let yj ← getWire ys j
      let yj' ← Word.xor yj r
      fullRefreshInnerM base i m ((ys.set i yi').set j yj')

/-- The outer loop of the full refresh. -/
def fullRefreshOuterM (base : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, ys => pure ys
  | m + 1, ys => do
      -- The outer loop index is `i = ys.length - (m + 1)`.
      let i := ys.length - (m + 1)
      let ys ← fullRefreshInnerM base i m ys
      fullRefreshOuterM base m ys

/-- The full refresh of a list of wires: for each pair `i < j`, one new random value goes to
wire `i` and to wire `j`. -/
def fullRefreshM (base : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  fullRefreshOuterM base xs.length xs

end FullRefresh

/-- The program of the full refresh. -/
def fullRefreshBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let ys ← fullRefreshM (randId 1 n 0) (shareIds n 0)
  pure [ys]

/-- The full refresh with `n` shares and `n * (n - 1) / 2` random values. -/
def fullRefresh (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k)

namespace FullRefresh

variable {N k base : ℕ}

private def row (n i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (i, n - (m + 1)) :: row n i m

private def rows (n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => row n (n - (m + 1)) m ++ rows n m

private theorem mem_row {n m : ℕ} (hm : m ≤ n) (i a b : ℕ) :
    (a,b) ∈ row n i m ↔ a = i ∧ n-m ≤ b ∧ b < n := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    rw [row, List.mem_cons, Prod.mk.injEq, ih (by omega)]
    omega

private theorem row_nodup {n m : ℕ} (hm : m ≤ n) (i : ℕ) : (row n i m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [row, List.nodup_cons, mem_row (by omega)]
    exact ⟨by omega, ih (by omega)⟩

private theorem mem_rows {n m : ℕ} (hm : m ≤ n) (a b : ℕ) :
    (a,b) ∈ rows n m ↔ n-m ≤ a ∧ a < b ∧ b < n := by
  induction m with
  | zero => simp [rows]; omega
  | succ m ih =>
    rw [rows, List.mem_append, mem_row (by omega), ih (by omega)]
    omega

private theorem rows_nodup {n m : ℕ} (hm : m ≤ n) : (rows n m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    have h : m ≤ n := by omega
    rw [rows, List.nodup_append]
    refine ⟨row_nodup h _, ih h, ?_⟩
    rintro ⟨i,j⟩ hi _ hj rfl
    rw [mem_row h] at hi
    rw [mem_rows h] at hj
    omega

private abbrev pairs (n : ℕ) := n * (n - 1) / 2

private theorem double_step (n : ℕ) : (n+1) * n = n * (n-1) + 2*n := by
  rw [Nat.succ_mul]
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.succ_sub_one, Nat.mul_succ (n+1) n]
    omega

private theorem twice_pairs (n : ℕ) : 2 * pairs n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pairs at *
    rw [Nat.succ_sub_one, double_step]
    omega

private theorem pairs_succ (n : ℕ) : pairs (n+1) = n + pairs n := by
  have h := twice_pairs n
  have h' := twice_pairs (n+1)
  rw [Nat.succ_sub_one, double_step] at h'
  omega

/-- The trace records each pair of updated positions in program order. -/
private inductive Chain (base : ℕ) :
    List (ℕ × ℕ) → Word.State k N → List WireId → Word.State k N → List WireId → Prop
  | nil (s xs) : Chain base [] s xs s xs
  | cons {s t u : Word.State k N} {xs ys : List WireId} {es} {i j a b : ℕ}
      (hij : i < j) (hj : j < xs.length) (hv : Valid s xs)
      (hr : base + s.nextRand < N) (st : Step s t 2 1 0)
      (ha : a < N + t.size) (hb : b < N + t.size)
      (cover : ∀ w, N + s.size ≤ w → w < N + t.size → w = a ∨ w = b)
      (val : ∀ x,
        valAt t x a = valAt s x (xs.get ⟨i,Nat.lt_trans hij hj⟩) ^^^ valAt s x (base+s.nextRand) ∧
        valAt t x b = valAt s x xs[j] ^^^ valAt s x (base+s.nextRand))
      (tail : Chain base es t ((xs.set i a).set j b) u ys) :
      Chain base ((i,j) :: es) s xs u ys

private theorem Chain.append {s t u : Word.State k N} {xs ys zs es fs}
    (h : Chain base es s xs t ys) (h' : Chain base fs t ys u zs) :
    Chain base (es ++ fs) s xs u zs := by
  induction h with
  | nil => exact h'
  | cons hij hj hv hr st ha hb hc he _ ih =>
    exact .cons hij hj hv hr st ha hb hc he (ih h')

private theorem valid_set {s : Word.State k N} {xs : List WireId} (h : Valid s xs)
    (i : ℕ) {a : WireId} (ha : a < N + s.size) : Valid s (xs.set i a) := by
  intro b hb
  rcases List.mem_or_eq_of_mem_set hb with h' | rfl
  · exact h b h'
  · exact ha

private theorem inner_run (s : Word.State k N) (xs : List WireId) (i m : ℕ)
    (hx : Valid s xs) (hi : i+m < xs.length) (hr : base + s.nextRand + m ≤ N) :
    ∃ ys t, fullRefreshInnerM base i m xs s = (ys,t) ∧
      Step s t (2*m) m 0 ∧ Valid t ys ∧ ys.length = xs.length ∧
      Chain base (row xs.length i m) s xs t ys := by
  induction m generalizing s xs with
  | zero => exact ⟨xs,s,rfl,.refl _,hx,rfl,.nil _ _⟩
  | succ m ih =>
    let j := xs.length - (m+1)
    have hij : i < j := by unfold j; omega
    have hj : j < xs.length := by unfold j; omega
    have hi' := Nat.lt_trans hij hj
    have hr' : base + s.nextRand < N := by omega
    obtain ⟨u,v,t,a,b,eu,ev,et,ht,ha,hb,hc,he⟩ :=
      run_maskPair s hr' (hx.get i hi') (hx.get j hj)
    let zs := (xs.set i a).set j b
    have hz : Valid t zs := valid_set (valid_set (ht.keep hx) i ha) j hb
    have len : zs.length = xs.length := by simp [zs]
    obtain ⟨ys,w,ew,hw,hy,ly,tail⟩ := ih t zs hz (by omega) (by rw [ht.rand]; omega)
    refine ⟨ys,w,?_, (ht.trans hw).cast (by omega) (by omega) rfl,hy,ly.trans len,?_⟩
    · unfold j at *
      rw [fullRefreshInnerM]
      simp only [BuildM.bind_apply, eu, BuildM.getWire_eq u xs i hi', ev,
        BuildM.getWire_eq v xs _ hj, et]
      exact ew
    · rw [row]
      rw [len] at tail
      exact .cons hij hj hx hr' ht ha hb hc he tail

private theorem outer_run (s : Word.State k N) (xs : List WireId) (m : ℕ)
    (hx : Valid s xs) (hm : m ≤ xs.length) (hr : base + s.nextRand + pairs m ≤ N) :
    ∃ ys t, fullRefreshOuterM base m xs s = (ys,t) ∧
      Step s t (2 * pairs m) (pairs m) 0 ∧ Valid t ys ∧ ys.length = xs.length ∧
      Chain base (rows xs.length m) s xs t ys := by
  induction m generalizing s xs with
  | zero => exact ⟨xs,s,rfl,.refl _,hx,rfl,.nil _ _⟩
  | succ m ih =>
    rw [pairs_succ] at hr
    let i := xs.length - (m+1)
    obtain ⟨zs,t,et,ht,hz,lz,head⟩ := inner_run (base := base) s xs i m hx
      (by unfold i; omega) (by omega)
    obtain ⟨ys,u,eu,hu,hy,ly,tail⟩ := ih t zs hz (by omega) (by rw [ht.rand]; omega)
    refine ⟨ys,u,?_, (ht.trans hu).cast (by rw [pairs_succ, Nat.mul_add])
      (pairs_succ _).symm rfl, hy, ly.trans lz, ?_⟩
    · unfold i at et
      rw [fullRefreshOuterM]
      simp only [BuildM.bind_apply, et]
      exact eu
    · rw [rows]
      rw [lz] at tail
      exact head.append tail

private theorem full_run (n k : ℕ) :
    ∃ ys t, (fullRefreshBody n k).run' = ([ys],t) ∧
      t.ok = true ∧ t.size = n * (n-1) ∧ t.nextRand = pairs n ∧ Valid t ys ∧ ys.length = n ∧
      Chain (randId 1 n 0) (rows n n) (BuildState.empty _ _) (shareIds n 0) t ys := by
  let s := BuildState.empty (wordSignature k) (1*n + pairs n)
  have len : (shareIds n 0).length = n := by simp [shareIds]
  obtain ⟨ys,t,et,ht,hy,ly,hc⟩ := outer_run (base := randId 1 n 0) s (shareIds n 0) n
    (valid_shares s 0 (by decide)) len.ge le_rfl
  rw [len] at hc
  refine ⟨ys,t,?_,ht.ok,?_,ht.rand.trans (Nat.zero_add _),hy,ly.trans len,hc⟩
  · simp only [fullRefreshBody, fullRefreshM, len, BuildM.run', BuildM.bind_apply,
      BuildM.pure_apply]
    rw [et]
  · exact ht.size.trans ((Nat.zero_add _).trans (twice_pairs n))

private theorem fold_set (xs : List (BitVec k)) {i : ℕ} (hi : i < xs.length) (r : BitVec k) :
    (xs.set i (xs[i] ^^^ r)).foldr (· ^^^ ·) 0 = xs.foldr (· ^^^ ·) 0 ^^^ r := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, List.foldr_cons]
      ac_rfl
    | succ i =>
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.foldr_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hi), BitVec.xor_assoc]

private theorem Chain.xor_eq {s t : Word.State k N} {xs ys es}
    (h : Chain base es s xs t ys) (x : Fin N → BitVec k) :
    (ys.map (valAt t x)).foldr (· ^^^ ·) 0 = (xs.map (valAt s x)).foldr (· ^^^ ·) 0 := by
  induction h with
  | nil => rfl
  | @cons s t u xs ys es i j a b hij hj hv hr st ha hb cover val tail ih =>
    rw [ih, List.map_set, List.map_set, st.map hv, (val x).1, (val x).2]
    let r := valAt s x (base+s.nextRand)
    let vs := xs.map (valAt s x)
    have hi' : i < vs.length := by simpa [vs] using Nat.lt_trans hij hj
    have hj' : j < (vs.set i (vs[i] ^^^ r)).length := by simpa [vs] using hj
    have e := fold_set _ hj' r
    rw [fold_set vs hi' r] at e
    simp only [vs, List.getElem_set_ne (Nat.ne_of_lt hij), List.getElem_map] at e
    exact e.trans (by simp [BitVec.xor_assoc])

private theorem Chain.old {s t : Word.State k N} {xs ys es}
    (h : Chain base es s xs t ys) (x : Fin N → BitVec k) (w : ℕ) (hw : w < N + s.size) :
    valAt t x w = valAt s x w := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ st _ _ _ _ _ ih => exact (ih (st.valid hw)).trans (st.old x w hw)

private theorem Chain.rand {s t : Word.State k N} {xs ys es}
    (h : Chain base es s xs t ys) : t.nextRand = s.nextRand + es.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ st _ _ _ _ _ ih => rw [ih, st.rand, List.length_cons]; omega

private def edge (i p : ℕ) : ℕ × ℕ := (min i p, max i p)

/-- A position keeps its difference until its pair with the free position occurs. -/
private def pending (es : List (ℕ × ℕ)) (p : ℕ) (δ : ℕ → BitVec k) (i : ℕ) :=
  if edge i p ∈ es then δ i else 0

private def maskDiff (p : ℕ) (δ : ℕ → BitVec k) (e : ℕ × ℕ) :=
  if p = e.1 then δ e.2 else if p = e.2 then δ e.1 else 0

private theorem edge_eq {i j l p : ℕ} (h : i < j) :
    edge l p = (i,j) ↔ (l = i ∧ p = j) ∨ (l = j ∧ p = i) := by
  simp only [edge, Prod.mk.injEq]
  omega

private theorem pending_step {i j p l : ℕ} {es : List (ℕ × ℕ)}
    (hij : i < j) (hn : (i,j) ∉ es) (hl : l = i ∨ l = j) (hp : l ≠ p)
    (δ : ℕ → BitVec k) :
    pending ((i,j)::es) p δ l ^^^ maskDiff p δ (i,j) = pending es p δ l := by
  by_cases he : edge l p = (i,j)
  · have eq : maskDiff p δ (i,j) = δ l := by
      rcases (edge_eq hij).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [maskDiff, ne_of_gt hij]
    simp [pending, he, hn, eq]
  · have h := mt (edge_eq (l := l) (p := p) hij).mpr he
    have hi : p ≠ i := by omega
    have hj : p ≠ j := by omega
    simp [pending, he, maskDiff, hi, hj]

private theorem xor_step (a b d r : BitVec k) :
    a ^^^ d ^^^ (b ^^^ r) = a ^^^ b ^^^ (d ^^^ r) := by ac_rfl

/-- Label each gate by its position. The same labels work for any choice of free position. -/
private theorem Chain.couple {s u : Word.State k N} {xs ys es}
    (h : Chain base es s xs u ys) (hn : es.Nodup) (budget : base+s.nextRand+es.length ≤ N) :
    ∃ tag : ℕ → ℕ, ∀ (p : ℕ) (δ : ℕ → BitVec k) (x y : Fin N → BitVec k),
      (∀ i (hi : i < xs.length), i ≠ p →
        valAt s y xs[i] = valAt s x xs[i] ^^^ pending es p δ i) →
      (∀ l (hl : l < es.length),
        valAt s y (base+s.nextRand+l) =
          valAt s x (base+s.nextRand+l) ^^^ maskDiff p δ es[l]) →
      (∀ i (hi : i < ys.length), i ≠ p → valAt u y ys[i] = valAt u x ys[i]) ∧
      ∀ w, N+s.size ≤ w → w < N+u.size → tag w ≠ p → δ (tag w) = 0 →
        valAt u y w = valAt u x w := by
  induction h with
  | nil =>
    refine ⟨fun _ => 0, fun p δ x y hv _ => ⟨?_, ?_⟩⟩
    · intro i hi hp
      simpa [pending] using hv i hi hp
    · intro w hw hw'
      exact False.elim (Nat.not_lt.mpr hw hw')
  | @cons s t u xs ys es i j a b hij hj hv hr st ha hb cover val tail ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    rw [List.length_cons] at budget
    obtain ⟨tag,hg⟩ := ih hnd (by rw [st.rand]; omega)
    refine ⟨fun w => if w < N+t.size then if w = a then i else j else tag w, ?_⟩
    intro p δ x y hx hρ
    have head := hρ 0 (by simp)
    rw [Nat.add_zero, List.getElem_cons_zero] at head
    have hi := Nat.lt_trans hij hj
    have eqA (hp : i ≠ p) : valAt t y a = valAt t x a ^^^ pending es p δ i := by
      rw [(val y).1, (val x).1, List.get_eq_getElem, hx i hi hp, head, xor_step,
        pending_step hij hne (.inl rfl) hp]
    have eqB (hp : j ≠ p) : valAt t y b = valAt t x b ^^^ pending es p δ j := by
      rw [(val y).2, (val x).2, hx j hj hp, head, xor_step,
        pending_step hij hne (.inr rfl) hp]
    have next : ∀ l (hl : l < ((xs.set i a).set j b).length), l ≠ p →
        valAt t y ((xs.set i a).set j b)[l] =
          valAt t x ((xs.set i a).set j b)[l] ^^^ pending es p δ l := by
      intro l hl hp
      by_cases hjl : j = l
      · subst l
        rw [List.getElem_set_self, eqB hp]
      rw [List.getElem_set_ne hjl]
      by_cases hil : i = l
      · subst l
        rw [List.getElem_set_self, eqA hp]
      have hl' : l < xs.length := by simpa using hl
      have hne' : edge l p ≠ (i,j) := by rw [Ne, edge_eq hij]; omega
      rw [List.getElem_set_ne hil, st.old _ _ (hv.get l hl'), st.old x _ (hv.get l hl'),
        hx l hl' hp]
      simp [pending, hne']
    obtain ⟨out, wires⟩ := hg p δ x y next (by
      intro l hl
      have hv' : base+s.nextRand+(l+1) < N+s.size := by omega
      rw [st.rand, show base + (s.nextRand+1) + l = base+s.nextRand+(l+1) by omega,
        st.old _ _ hv', st.old x _ hv']
      exact hρ (l+1) (by simp [hl]))
    refine ⟨out, ?_⟩
    intro w hw hw' hp hd
    by_cases ht : w < N + t.size
    · simp only [ht, ↓reduceIte] at hp hd
      rw [tail.old y w ht, tail.old x w ht]
      by_cases e : w = a
      · subst w
        simp only [↓reduceIte] at hp hd
        rw [eqA hp]
        simp [pending, hd]
      · have e' := (cover w hw ht).resolve_left e
        simp only [e, ↓reduceIte] at hp hd
        rw [e', eqB hp]
        simp [pending, hd]
    · simp only [ht, ↓reduceIte] at hp hd
      exact wires w (Nat.le_of_not_gt ht) hw' hp hd

variable {n : ℕ}

private def delta (x y : Fin 1 → Fin n → BitVec k) (i : ℕ) : BitVec k :=
  if hi : i < n then x 0 ⟨i,hi⟩ ^^^ y 0 ⟨i,hi⟩ else 0

private theorem sni_of_labels {W R : Type} [DecidableEq W] [Fintype R]
    (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) (label : W → ℕ)
    (sim : ∀ (p : ℕ), p < n → ∀ x y, ∃ e : R ≃ R, ∀ ρ,
      (∀ w, label w ≠ p → delta x y (label w) = 0 → G.wire w y (e ρ) = G.wire w x ρ) ∧
      ∀ (j : Fin n), j.val ≠ p → G.output y (e ρ) 0 j = G.output x ρ 0 j) :
    IsSNI G (n-1) := by
  by_cases hn : n = 0
  · rw [show n-1 = 0 by omega]
    exact isSNI_zero _
  intro P O h
  let T := P.image label
  let S := Finset.univ.filter (fun j : Fin n => j.val ∈ T)
  have hc : S.card ≤ P.card := by
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    refine (Finset.card_le_card (t := T) ?_).trans Finset.card_image_le
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  let A := O.image (fun z => z.2.val)
  have ht : (T ∪ A).card < (Finset.range n).card := by
    rw [Finset.card_range]
    exact Nat.lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) (by omega)
  obtain ⟨p,hp,free⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  refine ⟨fun _ => S, fun _ => hc, ?_⟩
  intro x y hxy
  obtain ⟨e,he⟩ := sim p (Finset.mem_range.mp hp) x y
  apply sameDist_of_equiv e
  intro ρ
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · have hm : label w ∈ T := Finset.mem_image_of_mem _ hw
    apply (he ρ).1 w
    · intro e
      exact free (Finset.mem_union_left _ (e ▸ hm))
    · unfold delta
      split
      · rename_i hi
        have eq := hxy 0 ⟨label w,hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
        simp [eq]
      · rfl
  · obtain ⟨⟨l,j⟩,hj,hw⟩ := Finset.mem_image.mp hw
    rw [Subsingleton.elim l 0] at hw
    simp only [Gadget.obs, ← hw]
    apply (he ρ).2 j
    intro e
    have hm : j.val ∈ A := Finset.mem_image_of_mem (fun z => z.2.val) hj
    exact free (Finset.mem_union_right _ (e ▸ hm))

private def shift (n p : ℕ) (δ : ℕ → BitVec k) (ρ : Fin (pairs n) → BitVec k)
    (q : Fin (pairs n)) := ρ q ^^^ maskDiff p δ ((rows n n).getD q.val (0,0))

private def shiftEquiv (n p : ℕ) (δ : ℕ → BitVec k) :
    Equiv.Perm (Fin (pairs n) → BitVec k) :=
  Function.Involutive.toPerm (shift n p δ) (by
    intro ρ
    funext q
    simp [shift, BitVec.xor_assoc])

private theorem couple_inputs {ys t} (h : Chain (randId 1 n 0) (rows n n)
    (BuildState.empty _ _) (shareIds n 0) (t : Word.State k (1*n + pairs n)) ys)
    (hr : t.nextRand = pairs n) :
    ∃ tag : ℕ → ℕ, ∀ (p : ℕ), p < n → ∀ x y (ρ : Fin (pairs n) → BitVec k),
      let δ := delta (n := n) x y
      let σ := shift n p δ ρ
      (∀ i (hi : i < ys.length), i ≠ p →
        valAt t (inputs y σ) ys[i] = valAt t (inputs x ρ) ys[i]) ∧
      ∀ w, 1*n + pairs n ≤ w → w < 1*n + pairs n + t.size → tag w ≠ p → δ (tag w) = 0 →
        valAt t (inputs y σ) w = valAt t (inputs x ρ) w := by
  have len : (rows n n).length = pairs n := by
    simpa [BuildState.empty, hr] using h.rand.symm
  obtain ⟨tag,ht⟩ := h.couple (rows_nodup le_rfl) (by simp [randId, BuildState.empty, len])
  refine ⟨tag, ?_⟩
  intro p hp x y ρ
  let s := BuildState.empty (wordSignature k) (1*n + pairs n)
  let σ := shift n p (delta x y) ρ
  apply ht p (delta x y) (inputs x ρ) (inputs y σ)
  · intro i hi hip
    have hi' : i < n := by simpa [shareIds] using hi
    have he : edge i p ∈ rows n n := by
      unfold edge
      rw [mem_rows le_rfl]
      omega
    have id : (shareIds n 0)[i] = shareId n 0 i := by
      simp only [shareIds, List.getElem_map, List.getElem_range]
    rw [id]
    refine (valAt_share s y σ 0 ⟨i,hi'⟩).trans ?_
    have v : valAt s (inputs x ρ) (shareId n 0 i) = x 0 ⟨i,hi'⟩ := valAt_share s x ρ 0 ⟨i,hi'⟩
    rw [v]
    simp [pending, he, delta, hi', ← BitVec.xor_assoc]
  · intro l hl
    let q : Fin (pairs n) := ⟨l, len ▸ hl⟩
    have eq : σ q = ρ q ^^^ maskDiff p (delta x y) (rows n n)[l] := by
      unfold σ shift
      rw [← List.getElem_eq_getD (h := hl)]
    exact (valAt_rand s y σ q).trans (eq.trans
      (congrArg (· ^^^ maskDiff p (delta x y) (rows n n)[l]) (valAt_rand s x ρ q).symm))

private theorem secure (n k : ℕ) :
    IsSNI ((fullRefresh n k).toGadget (wordInterp k)) (n-1) := by
  obtain ⟨ys,t,e,_,_,hr,_,len,h⟩ := full_run n k
  obtain ⟨tag,ht⟩ := couple_inputs h hr
  let c := fullRefresh n k
  let G := c.toGadget (wordInterp k)
  let label : Option (Wire c.inputCount c.size) → ℕ
    | none => 0
    | some (.input a) =>
      match c.src a with
      | .inl i => i.2.val
      | .inr q => ((rows n n).getD q.val (0,0)).1
    | some (.gate i) => tag (1*n + pairs n + i.val)
  apply sni_of_labels G label
  intro p hp x y
  let δ := delta x y
  refine ⟨shiftEquiv n p δ, ?_⟩
  intro ρ
  change Fin (pairs n) → BitVec k at ρ
  let σ := shift n p δ ρ
  obtain ⟨out,wires⟩ := ht p hp x y ρ
  constructor
  · rintro (_ | (a | i)) hfree hd
    · rfl
    · cases ha : c.src a with
      | inl ij =>
        obtain ⟨l,j⟩ := ij
        simp only [label, ha, delta, j.isLt, ↓reduceDIte, Fin.eta] at hd
        have eq : y 0 j = x 0 j := by
          simpa [← BitVec.xor_assoc] using congrArg (x 0 j ^^^ ·) hd
        have hxy : y l j = x l j := by rw [Subsingleton.elim l 0]; exact eq
        exact (c.toGadget_wire_input_share _ y σ a _ ha).trans
          (hxy.trans (c.toGadget_wire_input_share _ x ρ a _ ha).symm)
      | inr q =>
        simp only [label, ha] at hfree hd
        have eq : σ q = ρ q := by
          simp only [σ, shift, maskDiff, Ne.symm hfree, ↓reduceIte, δ, hd]
          simp
        exact (c.toGadget_wire_input_rand _ y σ a _ ha).trans
          (eq.trans (c.toGadget_wire_input_rand _ x ρ a _ ha).symm)
    · let a := 1*n + pairs n + i.val
      have hi : i.val < t.size := by
        have es : c.size = t.size := congrArg (fun res => res.2.size) e
        exact i.isLt.trans_eq es
      have value (z : Fin 1 → Fin n → BitVec k) (r : Fin (pairs n) → BitVec k) :
          G.wire (some (.gate i)) z r = valAt t (inputs z r) a := by
        have hw := wire_val (o := n) (fullRefreshBody n k) z r
          (Wire.toId (Wire.gate (inputCount := 1*n + pairs n)
            (show Fin (fullRefreshBody n k).run'.2.size from i)))
        rw [resolve_toId] at hw
        exact hw.trans (by change valAt (fullRefreshBody n k).run'.2 _ a = _; rw [e])
      exact (value y σ).trans ((wires a (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
        hfree hd).trans (value x ρ).symm)
  · intro j hj
    have hj' : j.val < ys.length := len.symm ▸ j.isLt
    have value (z : Fin 1 → Fin n → BitVec k) (r : Fin (pairs n) → BitVec k) :
        G.output z r 0 j = valAt t (inputs z r) ys[j.val] := by
      have he := congrArg (fun xs => xs[j.val]?) (output_list e len z r 0)
      simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta,
        List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at he
      exact Option.some.inj he
    exact (value y σ).trans ((out j.val hj' hj).trans (value x ρ).symm)

end FullRefresh

theorem fullRefresh_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k) = true := by
  obtain ⟨ys,t,e,h,_,hr,hy,hl,_⟩ := FullRefresh.full_run n k
  exact buildOk_single e h hr hy hl

/-- The cost is `n * (n - 1)` gates. -/
theorem fullRefresh_size (n k : ℕ) : (fullRefresh n k).size = n * (n - 1) := by
  obtain ⟨ys,t,e,_,hs,_⟩ := FullRefresh.full_run n k
  change (fullRefreshBody n k).run'.2.size = _
  rw [e]
  exact hs

/-- Correctness: the refresh keeps the secret. -/
theorem fullRefresh_implements (n k : ℕ) :
    Implements ((fullRefresh n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s) := by
  obtain ⟨ys,t,e,_,_,_,_,len,h⟩ := FullRefresh.full_run n k
  intro x ρ l
  rw [Subsingleton.elim l 0]
  have hv := (output_list e len x ρ 0)
  refine (congrArg (List.foldr (· ^^^ ·) 0) hv).trans ((h.xor_eq (inputs x ρ)).trans ?_)
  exact congrArg (List.foldr (· ^^^ ·) 0) (map_shares _ x ρ 0)

/-- The full refresh is `(n - 1)`-SNI (Barthe et al., CCS 2016). -/
theorem fullRefresh_isSNI (n k : ℕ) :
    IsSNI ((fullRefresh n k).toGadget (wordInterp k)) (n - 1) := by
  exact FullRefresh.secure n k

end Masking
