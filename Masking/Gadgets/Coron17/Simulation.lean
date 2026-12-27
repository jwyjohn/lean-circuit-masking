/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Execution
public import Masking.Gadgets.Coron17.Coupling

/-!
# The conversion of Coron (CHES 2017): simulation of the program

`Masking.Coron.simulate_cm` is the main statement. It gives a simulator for each set `P` of probes
in a call of `C n` with `n ≥ 2` and each set `O` of output shares. The simulator needs at most
`|P|` input shares if `|P| + |O| < n`. For a larger number of observations, `Masking.Coron.Secure`
gives no bound for the number of input shares. The proof is an induction on `n`.

* `Masking.Coron.simulate_two`: the call for two shares.
* `Masking.Coron.simulate_branch`: one branch of the recursion, thus a refresh, a compression
  and a call of `C (n - 1)`. A branch has the same simulation property as the function `C` of
  Bettale, Coron and Zeitoun (`Masking.BCZ.SimulationAux`).
* `Masking.Coron.simulate_level`: one level of the recursion with its two branches.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word BCZ

variable {k N base n m : ℕ}

/-- A permutation of the random values of a call matches all the wires in `J`, for each pair of
inputs with the relation `R`. -/
def Sim (n r base : ℕ) (R : Words n k → Words n k → Prop) (s t : Word.State k N)
    (xs : List WireId) (J : Finset WireId) : Prop :=
  ∀ a b : Words n k, R a b → ∃ d : Equiv.Perm (Words r k), ∀ x y : Words N k,
    ports n s xs x = a → ports n s xs y = b → masks r base s y = d (masks r base s x) →
      ∀ j ∈ J, valAt t x j = valAt t y j

/-- A call with `n` inputs and `n` outputs has a simulator for the probes `P` and the output
wires `O`. With less than `n` observations the simulator needs at most `P.card` inputs. -/
def Secure (n r base : ℕ) (s t : Word.State k N) (xs : List WireId) (P O : Finset WireId) :
    Prop :=
  ∃ S : Finset (Fin n), (P.card + O.card < n → S.card ≤ P.card) ∧
    Sim n r base (fun a b => ∀ i ∈ S, a i = b i) s t xs (P ∪ O)

/-! ### Sequential composition -/

private theorem split_masks {l r₁ r₂ : ℕ} {s v w : Word.State k N}
    (hr : base + s.nextRand + (l + (r₁ + r₂)) ≤ N)
    (hv : v.nextRand = s.nextRand + l) (hw : w.nextRand = v.nextRand + r₁) :
    ∃ e : Words (l + (r₁ + r₂)) k ≃ Words l k × Words r₁ k × Words r₂ k,
      ∀ x, e (masks (l + (r₁ + r₂)) base s x) =
        (masks l base s x, masks r₁ base v x, masks r₂ base w x) := by
  refine ⟨(Fin.appendEquiv l (r₁ + r₂)).symm.trans
    ((Equiv.refl _).prodCongr (Fin.appendEquiv r₁ r₂).symm), fun x => ?_⟩
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · rfl
  · change valAt s x (base + s.nextRand + (l + i.val)) = valAt v x (base + v.nextRand + i.val)
    have hi : i.val < r₁ := i.isLt
    have h₁ : base + s.nextRand + (l + i.val) < N := by omega
    have h₂ : base + v.nextRand + i.val < N := by omega
    rw [valAt_input s x _ h₁, valAt_input v x _ h₂]
    exact congrArg x (Fin.ext (by simp [hv, Nat.add_assoc]))
  · change valAt s x (base + s.nextRand + (l + (r₁ + i.val))) =
      valAt w x (base + w.nextRand + i.val)
    have hi : i.val < r₂ := i.isLt
    have h₁ : base + s.nextRand + (l + (r₁ + i.val)) < N := by omega
    have h₂ : base + w.nextRand + i.val < N := by omega
    rw [valAt_input s x _ h₁, valAt_input w x _ h₂]
    exact congrArg x (Fin.ext (by simp [hw, hv, Nat.add_assoc]))

/-- Compose a local part that uses `l` random values with two calls. The inputs of the calls are
the functions `F₁` and `F₂` of the inputs and of the local random values. The relation `K`
describes the local observations. -/
theorem Sim.seq {l n₁ n₂ r₁ r₂ : ℕ} {s v w t₁ t₂ t : Word.State k N} {xs ys zs : List WireId}
    {J J₁ J₂ : Finset WireId} {R : Words n k → Words n k → Prop}
    {Q₁ : Words n₁ k → Words n₁ k → Prop} {Q₂ : Words n₂ k → Words n₂ k → Prop}
    (F₁ : Words n k → Words l k → Words n₁ k) (F₂ : Words n k → Words l k → Words n₂ k)
    (K : Words n k → Words n k → Words l k → Words l k → Prop)
    (hr : base + s.nextRand + (l + (r₁ + r₂)) ≤ N)
    (cv : v.nextRand = s.nextRand + l) (cw : w.nextRand = v.nextRand + r₁)
    (hF₁ : ∀ x, ports n₁ v ys x = F₁ (ports n s xs x) (masks l base s x))
    (hF₂ : ∀ x, ports n₂ w zs x = F₂ (ports n s xs x) (masks l base s x))
    (hs : ∀ a b, R a b → ∃ d : Equiv.Perm (Words l k), ∀ ρ,
      K a b ρ (d ρ) ∧ Q₁ (F₁ a ρ) (F₁ b (d ρ)) ∧ Q₂ (F₂ a ρ) (F₂ b (d ρ)))
    (h₁ : Sim n₁ r₁ base Q₁ v t₁ ys J₁) (h₂ : Sim n₂ r₂ base Q₂ w t₂ zs J₂)
    (hm : ∀ x y, K (ports n s xs x) (ports n s xs y) (masks l base s x) (masks l base s y) →
      (∀ j ∈ J₁, valAt t₁ x j = valAt t₁ y j) → (∀ j ∈ J₂, valAt t₂ x j = valAt t₂ y j) →
      ∀ j ∈ J, valAt t x j = valAt t y j) :
    Sim n (l + (r₁ + r₂)) base R s t xs J := by
  obtain ⟨e, he⟩ := split_masks hr cv cw
  intro a b hab
  obtain ⟨d, hd⟩ := hs a b hab
  have choose₁ (ρ) := h₁ _ _ (hd ρ).2.1
  have choose₂ (ρ) := h₂ _ _ (hd ρ).2.2
  let g := d.prodShear fun ρ => (choose₁ ρ).choose.prodCongr (choose₂ ρ).choose
  refine ⟨e.trans (g.trans e.symm), fun x y hx hy hxy => ?_⟩
  have hg : e (masks _ base s y) = g (e (masks _ base s x)) := by
    rw [hxy]
    exact e.apply_symm_apply _
  rw [he, he] at hg
  have hd' : masks l base s y = d (masks l base s x) := congrArg Prod.fst hg
  refine hm x y ?_ ?_ ?_
  · rw [hx, hy, hd']
    exact (hd _).1
  · exact (choose₁ _).choose_spec x y (by rw [hF₁, hx]) (by rw [hF₁, hy, hd'])
      (congrArg (fun p => p.2.1) hg)
  · exact (choose₂ _).choose_spec x y (by rw [hF₂, hx]) (by rw [hF₂, hy, hd'])
      (congrArg (fun p => p.2.2) hg)

/-- Compose a local part with one call. -/
theorem Sim.seq_one {l n₁ r₁ : ℕ} {s v t₁ t : Word.State k N} {xs ys : List WireId}
    {J J₁ : Finset WireId} {R : Words n k → Words n k → Prop}
    {Q₁ : Words n₁ k → Words n₁ k → Prop} (F₁ : Words n k → Words l k → Words n₁ k)
    (K : Words n k → Words n k → Words l k → Words l k → Prop)
    (hr : base + s.nextRand + (l + r₁) ≤ N)
    (cv : v.nextRand = s.nextRand + l) (cw : t₁.nextRand = v.nextRand + r₁)
    (hF₁ : ∀ x, ports n₁ v ys x = F₁ (ports n s xs x) (masks l base s x))
    (hs : ∀ a b, R a b → ∃ d : Equiv.Perm (Words l k), ∀ ρ,
      K a b ρ (d ρ) ∧ Q₁ (F₁ a ρ) (F₁ b (d ρ)))
    (h₁ : Sim n₁ r₁ base Q₁ v t₁ ys J₁)
    (hm : ∀ x y, K (ports n s xs x) (ports n s xs y) (masks l base s x) (masks l base s y) →
      (∀ j ∈ J₁, valAt t₁ x j = valAt t₁ y j) → ∀ j ∈ J, valAt t x j = valAt t y j) :
    Sim n (l + r₁) base R s t xs J :=
  Sim.seq (r₂ := 0) (n₂ := 0) (w := t₁) (t₂ := t₁) (zs := []) (J₂ := ∅)
    (Q₂ := fun _ _ => True) F₁ (fun _ _ i => i.elim0) K hr cv cw hF₁
    (fun _ => funext fun i => i.elim0)
    (fun a b h => (hs a b h).imp fun _ hd ρ => ⟨(hd ρ).1, (hd ρ).2, trivial⟩) h₁
    (fun _ _ _ => ⟨Equiv.refl _, by simp⟩) (fun x y h h' _ => hm x y h h')

/-! ### Regions -/

/-- Split the probes of a part at an intermediate state. -/
theorem split_region (s u t : Word.State k N) (P : Finset WireId)
    (h : ∀ j ∈ P, Region base s t j) :
    ∃ A B : Finset WireId, A.card + B.card = P.card ∧
      (∀ j ∈ A, Region base s u j) ∧ (∀ j ∈ B, Region base u t j) ∧
      ∀ j ∈ P, j ∈ A ∨ j ∈ B := by
  classical
  let pred := Region base s u
  refine ⟨P.filter pred, P.filter (fun j => ¬ pred j),
    Finset.card_filter_add_card_filter_not pred, ?_, ?_, ?_⟩
  · exact fun _ hj => (Finset.mem_filter.mp hj).2
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    rcases h j hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact Or.inl ⟨Nat.le_of_not_lt fun h => hj' (Or.inl ⟨lo,h⟩),hi⟩
    · exact Or.inr ⟨Nat.le_of_not_lt fun h => hj' (Or.inr ⟨lo,h⟩),hi⟩
  · intro j hj
    by_cases h : pred j <;> simp [hj, h]

/-- The wires of a part are valid after the part. -/
theorem region_bound {s t : Word.State k N} {j : WireId}
    (h : Region base s t j) (hr : base + t.nextRand ≤ N) : j < N + t.size := by
  rcases h with h | h
  · exact h.2
  · exact (h.2.trans_le hr).trans_le (Nat.le_add_right _ _)

/-- A random wire of the local part depends on the local random values only. -/
private theorem rand_eq {s v : Word.State k N} {l g r d : ℕ} (hv : Step s v g r d)
    (cv : v.nextRand = s.nextRand + l) (hr : base + v.nextRand ≤ N) {j : ℕ}
    (h₁ : base + s.nextRand ≤ j) (h₂ : j < base + v.nextRand) {x y : Words N k}
    (h : masks l base s x = masks l base s y) : valAt v x j = valAt v y j := by
  have hj : j < N + s.size := by omega
  rw [hv.old _ _ hj, hv.old _ _ hj]
  have e := congrFun h ⟨j - (base + s.nextRand), by omega⟩
  unfold masks at e
  rwa [show base + s.nextRand + (j - (base + s.nextRand)) = j by omega] at e

/-! ### The call for two shares -/

/-- The value of a gate of the conversion of two shares as a function of the inputs and of the
random values. -/
private def twoVal (a ρ : Words 2 k) (i : Fin 9) : BitVec k :=
  (goubinWires (a 0 ^^^ ρ 0) (a 1 ^^^ ρ 0) (ρ 1))[i.val]'(i.isLt)

/-- Apply a permutation to the first of two random values. -/
private def firstPerm (e : Equiv.Perm (BitVec k)) : Equiv.Perm (Words 2 k) where
  toFun ρ := ![e (ρ 0), ρ 1]
  invFun ρ := ![e.symm (ρ 0), ρ 1]
  left_inv ρ := by funext i; fin_cases i <;> simp
  right_inv ρ := by funext i; fin_cases i <;> simp

private theorem outPerm (a b c d : BitVec k) :
    ∃ e : Equiv.Perm (BitVec k), ∀ y, d - (b ^^^ e y) = c - (a ^^^ y) := by
  let f (y : BitVec k) := b ^^^ (d - c + (a ^^^ y))
  have hf : Function.Injective f := by
    intro y z h
    simpa [f] using h
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩),
    fun y => ?_⟩
  change d - (b ^^^ (b ^^^ (d - c + (a ^^^ y)))) = _
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  generalize a ^^^ y = z
  rw [sub_add_eq_sub_sub, sub_sub_cancel]

/-- The distribution of the wire value of one gate of the conversion of two shares does not depend on
the inputs. The permutation `d` can depend on the two inputs `a` and `b`. -/
private theorem two_match (i : Fin 9) (a b : Words 2 k) :
    ∃ d : Equiv.Perm (Words 2 k), ∀ ρ, twoVal a ρ i = twoVal b (d ρ) i := by
  have fst (a b r : BitVec k) : b ^^^ (r ^^^ (a ^^^ b)) = a ^^^ r := by
    ext i hi
    simp only [BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases r[i] <;> rfl
  have snd (a b c d r q : BitVec k) :
      (q ^^^ (a ^^^ b ^^^ (c ^^^ d))) ^^^ (d ^^^ (r ^^^ (a ^^^ b))) = q ^^^ (c ^^^ r) := by
    ext i hi
    simp only [BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases c[i] <;> cases d[i] <;> cases r[i] <;> cases q[i] <;> rfl
  let dA : Words 2 k := ![a 0 ^^^ b 0, 0]
  let dB : Words 2 k := ![a 1 ^^^ b 1, 0]
  let dW : Words 2 k := ![a 0 ^^^ b 0, a 0 ^^^ b 0 ^^^ (a 1 ^^^ b 1)]
  have kA (ρ : Words 2 k) : b 0 ^^^ shift dA ρ 0 = a 0 ^^^ ρ 0 ∧ shift dA ρ 1 = ρ 1 :=
    ⟨fst _ _ _, by simp [shift_apply, dA]⟩
  have kB (ρ : Words 2 k) : b 1 ^^^ shift dB ρ 0 = a 1 ^^^ ρ 0 := fst _ _ _
  have kW (ρ : Words 2 k) : b 0 ^^^ shift dW ρ 0 = a 0 ^^^ ρ 0 ∧
      shift dW ρ 1 ^^^ (b 1 ^^^ shift dW ρ 0) = ρ 1 ^^^ (a 1 ^^^ ρ 0) :=
    ⟨fst _ _ _, snd _ _ _ _ _ _⟩
  match i with
  | ⟨0, _⟩ =>
    refine ⟨shift dA, fun ρ => ?_⟩
    change a 0 ^^^ ρ 0 = b 0 ^^^ shift dA ρ 0
    rw [(kA ρ).1]
  | ⟨1, _⟩ =>
    refine ⟨shift dB, fun ρ => ?_⟩
    change a 1 ^^^ ρ 0 = b 1 ^^^ shift dB ρ 0
    rw [kB ρ]
  | ⟨2, _⟩ =>
    refine ⟨shift dW, fun ρ => ?_⟩
    change ρ 1 ^^^ (a 1 ^^^ ρ 0) = shift dW ρ 1 ^^^ (b 1 ^^^ shift dW ρ 0)
    rw [(kW ρ).2]
  | ⟨3, _⟩ =>
    refine ⟨shift dW, fun ρ => ?_⟩
    change a 0 ^^^ ρ 0 ^^^ (ρ 1 ^^^ (a 1 ^^^ ρ 0)) =
      b 0 ^^^ shift dW ρ 0 ^^^ (shift dW ρ 1 ^^^ (b 1 ^^^ shift dW ρ 0))
    rw [(kW ρ).1, (kW ρ).2]
  | ⟨4, _⟩ =>
    refine ⟨shift dW, fun ρ => ?_⟩
    change goubinPhi (a 0 ^^^ ρ 0) (ρ 1 ^^^ (a 1 ^^^ ρ 0)) =
      goubinPhi (b 0 ^^^ shift dW ρ 0) (shift dW ρ 1 ^^^ (b 1 ^^^ shift dW ρ 0))
    rw [(kW ρ).1, (kW ρ).2]
  | ⟨5, _⟩ =>
    refine ⟨shift dW, fun ρ => ?_⟩
    change a 0 ^^^ ρ 0 ^^^ goubinPhi (a 0 ^^^ ρ 0) (ρ 1 ^^^ (a 1 ^^^ ρ 0)) =
      b 0 ^^^ shift dW ρ 0 ^^^
        goubinPhi (b 0 ^^^ shift dW ρ 0) (shift dW ρ 1 ^^^ (b 1 ^^^ shift dW ρ 0))
    rw [(kW ρ).1, (kW ρ).2]
  | ⟨6, _⟩ =>
    refine ⟨shift dA, fun ρ => ?_⟩
    change a 0 ^^^ ρ 0 ^^^ ρ 1 = b 0 ^^^ shift dA ρ 0 ^^^ shift dA ρ 1
    rw [(kA ρ).1, (kA ρ).2]
  | ⟨7, _⟩ =>
    refine ⟨shift dA, fun ρ => ?_⟩
    change goubinPhi (a 0 ^^^ ρ 0) (ρ 1) = goubinPhi (b 0 ^^^ shift dA ρ 0) (shift dA ρ 1)
    rw [(kA ρ).1, (kA ρ).2]
  | ⟨8, _⟩ =>
    obtain ⟨e, he⟩ := outPerm (a 1) (b 1) (a 0 ^^^ a 1) (b 0 ^^^ b 1)
    refine ⟨firstPerm e, fun ρ => ?_⟩
    have out (c ρ : Words 2 k) : twoVal c ρ ⟨8, by decide⟩ = (c 0 ^^^ c 1) - (c 1 ^^^ ρ 0) := by
      refine (goubinWires_out _ _ _).trans ?_
      congr 1
      ext i hi
      simp only [BitVec.getElem_xor]
      cases (c 0)[i] <;> cases (c 1)[i] <;> cases (ρ 0)[i] <;> rfl
    rw [out, out]
    exact (he (ρ 0)).symm

/-- The call for two shares. For one observation, the distribution of the wire value does not depend on
the inputs. The permutation of the random values can depend on the two inputs. -/
theorem simulate_two (s t : Word.State k N) (z : WireId) (xs ds : List WireId)
    (hx : Valid s xs) (hl : xs.length = 2) (hr : base + s.nextRand + 2 ≤ N)
    (e : coronCM base z 2 xs s = (ds, t)) (P O : Finset WireId)
    (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ j ∈ O, j ∈ ds) :
    Secure 2 2 base s t xs P O := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  obtain ⟨u, eu, hu, vu⟩ := run_goubinSNI s a b (hx a (by simp)) (hx b (by simp)) hr
  have ex : coronCM base z 2 [a,b] s = ([N + s.size + 8, N + s.size + 1], u) :=
    (coronCM_two s base z a b).trans eu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ex.symm.trans e)
  have cls (j) (hj : j ∈ P ∪ O) : (∃ i : Fin 9, j = N + s.size + i.val) ∨
      (base + s.nextRand ≤ j ∧ j < base + u.nextRand) := by
    rcases Finset.mem_union.mp hj with hj | hj
    · rcases hp j hj with h | h
      · rw [hu.size] at h
        exact Or.inl ⟨⟨j - (N + s.size), Nat.sub_lt_left_of_lt_add h.1
          (Nat.lt_of_lt_of_eq h.2 (Nat.add_assoc _ _ _).symm)⟩, (Nat.add_sub_of_le h.1).symm⟩
      · exact Or.inr h
    · have h := ho j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨8, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
  have val (x : Words N k) (i : Fin 9) : valAt u x (N + s.size + i.val) =
      twoVal (ports 2 s [a,b] x) (masks 2 base s x) i := vu x i
  have cu : base + u.nextRand ≤ N := by rw [hu.rand]; omega
  by_cases h : P.card + O.card < 2
  · refine ⟨∅, fun _ => Nat.zero_le _, fun c c' _ => ?_⟩
    rcases Finset.eq_empty_or_nonempty (P ∪ O) with hJ | ⟨j, hj⟩
    · exact ⟨Equiv.refl _, by simp [hJ]⟩
    have one (l) (hl : l ∈ P ∪ O) : l = j :=
      Finset.card_le_one.mp ((Finset.card_union_le _ _).trans (by omega)) l hl j hj
    rcases cls j hj with ⟨i, rfl⟩ | hj'
    · obtain ⟨d, hd⟩ := two_match i c c'
      refine ⟨d, fun x y hX hY hxy l hl => ?_⟩
      rw [one l hl, val, val, hX, hY, hxy]
      exact hd _
    · refine ⟨Equiv.refl _, fun x y _ _ hxy l hl => ?_⟩
      rw [one l hl]
      exact rand_eq hu hu.rand cu hj'.1 hj'.2 hxy.symm
  · refine ⟨Finset.univ, fun h' => (h h').elim, fun c c' hc => ⟨Equiv.refl _, ?_⟩⟩
    have hcc : c = c' := funext fun i => hc i (Finset.mem_univ _)
    intro x y hX hY hxy j hj
    have hm : masks 2 base s y = masks 2 base s x := hxy
    rcases cls j hj with ⟨i, rfl⟩ | hj'
    · rw [val, val, hX, hY, hcc, hm]
    · exact rand_eq hu hu.rand cu hj'.1 hj'.2 hm.symm

/-! ### A branch -/

/-- The statement of the induction: each call of `C n` has a simulator. -/
def SecureCall (k N base : ℕ) (z : WireId) (n : ℕ) : Prop :=
  ∀ (s t : Word.State k N) (xs ds : List WireId), z < N + s.size → (∀ x, valAt s x z = 0) →
    Valid s xs → xs.length = n → base + s.nextRand + coronRand n ≤ N →
    coronCM base z n xs s = (ds, t) → ∀ P O : Finset WireId,
    (∀ j ∈ P, Region base s t j) → (∀ j ∈ O, j ∈ ds) → Secure n (coronRand n) base s t xs P O

/-- A branch has the simulation property of the function `C` of Bettale, Coron and Zeitoun. -/
theorem simulate_branch {z : WireId} (hm : 0 < m) (call : SecureCall k N base z (m + 1))
    (s t : Word.State k N) (xs ds : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Valid s xs) (hl : xs.length = m + 2)
    (hr : base + s.nextRand + (m + 1 + coronRand (m + 1)) ≤ N)
    (e : branchM base z (m + 1) xs s = (ds, t)) (P O : Finset WireId)
    (hp : ∀ j ∈ P, Region base s t j) (ho : ∀ j ∈ O, j ∈ ds) :
    SimulationAux (m + 1) (m + 1 + coronRand (m + 1)) base s t xs P O := by
  obtain ⟨ys, u, eu, hu, hy, ly, _, tr⟩ :=
    run_refreshLast (base := base) (n := m + 1) s xs hx hl (by omega)
  obtain ⟨ws, v, ev, hv, hw, lw, _, ci, cl, cg⟩ := run_compress (n := m) u ys hy ly
  have huv := hu.trans hv
  have cv : v.nextRand = s.nextRand + (m + 1) := huv.rand
  have hzv := huv.valid hz
  have vzv (x) : valAt v x z = 0 := (huv.old _ _ hz).trans (vz x)
  obtain ⟨ds', t', d', et, ht, _, _, _⟩ :=
    run_cm k N base z (m + 1) v ws hzv vzv hw lw (by omega)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (((branchM_run eu ev).trans et).symm.trans e)
  obtain ⟨C, A, hcard, hC, hA, split⟩ := split_region s v t' P hp
  obtain ⟨S, hS, sim⟩ := call v t' ws ds' hzv vzv hw lw (by omega) et A O hA ho
  have hF (x : Words N k) : ports (m + 1) v ws x =
      compressed (ports (m + 2) s xs x) (masks (m + 1) base s x) := by
    funext i
    cases i using Fin.lastCases with
    | cast i =>
      rw [compressed_castSucc]
      exact (ci x i).trans (tr.item x i.castSucc)
    | last =>
      rw [compressed_last]
      exact (cl x).trans (congrArg₂ (· ^^^ ·) (tr.item x (Fin.last m)) (tr.acc x))
  have classify (j : WireId) : ∃ i : Item m, j ∈ C → ∀ x y : Words N k,
      i.Holds (ports (m + 2) s xs x) (ports (m + 2) s xs y) (masks (m + 1) base s x)
        (masks (m + 1) base s y) → valAt v x j = valAt v y j := by
    by_cases hj : j ∈ C
    · rcases hC j hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · by_cases early : j < N + u.size
        · rcases tr.gate j h₁ early with ⟨i, h⟩ | h
          · cases i using Fin.lastCases with
            | cast i =>
              refine ⟨.ref i, fun _ x y hxy => ?_⟩
              rw [hv.old _ _ early, hv.old _ _ early, h x, h y]
              change compressed _ _ _ = compressed _ _ _ at hxy
              rwa [compressed_castSucc, compressed_castSucc] at hxy
            | last =>
              refine ⟨.pen, fun _ x y hxy => ?_⟩
              rw [hv.old _ _ early, hv.old _ _ early, h x, h y, hxy.2]
              exact congrArg (· ^^^ _) hxy.1
          · refine ⟨.acc, fun _ x y hxy => ?_⟩
            rw [hv.old _ _ early, hv.old _ _ early]
            exact h x y hxy.1 hxy.2
        · refine ⟨.last, fun _ x y hxy => ?_⟩
          rw [hv.size] at h₂
          have ej : j = N + u.size :=
            Nat.le_antisymm (Nat.le_of_lt_succ h₂) (Nat.le_of_not_lt early)
          change compressed _ _ _ = compressed _ _ _ at hxy
          rw [← hF, ← hF] at hxy
          rw [ej, cg, cg, ← cl, ← cl]
          exact hxy
      · exact ⟨.mask, fun _ x y hxy => rand_eq huv cv (by omega) h₁ h₂ hxy⟩
    · exact ⟨.mask, fun h => (hj h).elim⟩
  choose cls hcls using classify
  let K (a b : Words (m + 2) k) (ρ σ : Words (m + 1) k) : Prop :=
    ∀ j ∈ C, (cls j).Holds a b ρ σ
  obtain ⟨q, hq, sol⟩ : ∃ q : Request (m + 2),
      (P.card + O.card ≤ m + 1 → Budget (m + 1) P.card O.card q) ∧
      ∀ a b : Words (m + 2) k, Match q a b → ∃ d : Equiv.Perm (Words (m + 1) k), ∀ ρ,
        K a b ρ (d ρ) ∧ ∀ i ∈ S, compressed a ρ i = compressed b (d ρ) i := by
    by_cases h : P.card + O.card ≤ m + 1
    · by_cases h₀ : C.card = 0 ∧ P.card + O.card = m + 1
      · refine ⟨none, fun _ => h₀.2, fun a b hab => ?_⟩
        obtain ⟨d, hd⟩ := solve_all hm a b hab
        refine ⟨d, fun ρ => ⟨?_, fun i _ => congrFun (hd ρ) i⟩⟩
        intro j hj
        rw [Finset.card_eq_zero.mp h₀.1] at hj
        simp at hj
      · have hS := hS (by omega)
        have hE : (C.image cls ∪ S.image itemOf).card ≤ P.card := by
          have h₁ := Finset.card_union_le (C.image cls) (S.image itemOf)
          have h₂ := Finset.card_image_le (s := C) (f := cls)
          have h₃ := Finset.card_image_le (s := S) (f := itemOf)
          omega
        obtain ⟨q, hq, sol⟩ := solve_items (k := k) hm _ hE h
        refine ⟨q, fun _ => hq, fun a b hab => (sol a b hab).imp fun d hd ρ => ⟨?_, ?_⟩⟩
        · exact fun j hj => hd ρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
        · exact fun i hi => itemOf_holds
            (hd ρ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
    · refine ⟨some Finset.univ, fun h' => (h h').elim, fun a b hab => ⟨Equiv.refl _, ?_⟩⟩
      have hh : a = b := funext fun i => hab i (Finset.mem_univ _)
      subst b
      refine fun ρ => ⟨fun j _ => ?_, fun _ _ => rfl⟩
      cases cls j <;> simp [Item.Holds]
  refine ⟨q, hq, Sim.seq_one (l := m + 1) (v := v) (ys := ws) (t₁ := t') compressed K hr cv
    ht.rand hF sol sim fun x y hK hcall j hj => ?_⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · rcases split j hj with h | h
    · have hvalid := region_bound (hC _ h) (by omega)
      rw [ht.old _ _ hvalid, ht.old _ _ hvalid]
      exact hcls j h x y (hK j h)
    · exact hcall j (Finset.mem_union_left _ h)
  · exact hcall j (Finset.mem_union_right _ hj)

/-! ### A level of the recursion -/

/-- One level of the recursion: two branches after a refresh. -/
theorem simulate_level {z : WireId} (call : SecureCall k N base z (n + 2)) :
    SecureCall k N base z (n + 3) := by
  classical
  intro s t xs ds hz vz hx hl hr e P O hp ho
  have hcr : coronRand (n + 3) =
      n + 3 + ((n + 2 + coronRand (n + 2)) + (n + 2 + coronRand (n + 2))) := by
    rw [coronRand]
    omega
  rw [hcr] at hr ⊢
  have hxz : Valid s (xs ++ [z]) := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hx j h
    · exact (List.mem_singleton.mp h).symm ▸ hz
  obtain ⟨ys₀, u, eu, hu, hy₀, ly₀, _, tr⟩ := run_refreshLast (base := base) (n := n + 3) s
    (xs ++ [z]) hxz (by simp [hl]) (by omega)
  cases ys₀ with
  | nil => simp at ly₀
  | cons a ys =>
  have ha : a < N + u.size := hy₀ a (by simp)
  have hy : Valid u ys := fun j hj => hy₀ j (by simp [hj])
  have ly : ys.length = n + 3 := by simpa using ly₀
  obtain ⟨zs, v, ev, hv, hzs, lz, _, tp⟩ := run_psiShares u a ys ha hy ly (by omega)
  have huv := hu.trans hv
  have cv : v.nextRand = s.nextRand + (n + 3) := huv.rand
  have vzv (x) : valAt v x z = 0 := (huv.old _ _ hz).trans (vz x)
  have branch : Runs k N base z (n + 2) (2 * (n + 2) + 1 + coronGates (n + 2))
      (n + 2 + coronRand (n + 2)) (n + 3) (branchM base z (n + 2)) :=
    run_branch k N base z (n + 1)
  have hr₁ : base + v.nextRand + (n + 2 + coronRand (n + 2)) ≤ N := by omega
  obtain ⟨as, w, da, ew, hw, hA, lA, _⟩ := branch v ys
    (huv.valid hz) vzv (hv.keep hy) ly hr₁
  have cw := hw.rand
  have vzw (x) : valAt w x z = 0 := (hw.old _ _ (huv.valid hz)).trans (vzv x)
  have hr₂ : base + w.nextRand + (n + 2 + coronRand (n + 2)) ≤ N := by omega
  obtain ⟨bs, q, db, eq, hq, hB, lB, _⟩ := branch w zs
    (hw.valid (huv.valid hz)) vzw (hw.keep hzs) lz hr₂
  have cq := hq.rand
  obtain ⟨ws, f, ef, hf, _, _, _, tm⟩ := run_group (n := n + 1) q as bs (hq.keep hA) hB lA lB
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((coronCM_run eu ev ew eq ef).symm.trans e)
  -- The values after the refresh.
  let p (x : Words N k) := ports (n + 3) s xs x
  let ρ (x : Words N k) := masks (n + 3) base s x
  have hpad (x : Words N k) (i : ℕ) (hi : i < n + 4) :
      BCZ.read s (xs ++ [z]) x i = padZero (p x) ⟨i, hi⟩ := by
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := by simp [hl]; omega)]
    by_cases h : i < n + 3
    · rw [List.getElem_append_left (hl.symm ▸ h)]
      refine Eq.trans ?_ (padZero_castSucc (p x) ⟨i, h⟩).symm
      change _ = valAt s x (xs.getD i 0)
      rw [← List.getElem_eq_getD (h := hl.symm ▸ h)]
    · have ei : i = n + 3 := by omega
      subst i
      rw [List.getElem_append_right hl.le]
      refine Eq.trans ?_ (padZero_last (p x)).symm
      simpa [hl] using vz x
  have hpivot (x : Words N k) : valAt u x a = pivot (padZero (p x)) (turn (ρ x)) := by
    rw [pivot_eq, turn_apply, xorSum_turnFn]
    exact (tr.item x 0).trans (congrArg (· ^^^ _) (hpad x 0 (by omega)))
  have hrest (x : Words N k) (i : Fin (n + 3)) :
      BCZ.read u ys x i = rest (padZero (p x)) (turn (ρ x)) i := by
    rw [rest, turn_apply]
    cases i using Fin.lastCases with
    | cast i =>
      rw [turnFn_castSucc]
      exact (tr.item x i.succ).trans (congrArg (· ^^^ _) (hpad x (i.val + 1) (by omega)))
    | last =>
      rw [turnFn_last]
      exact (tr.acc x).trans (congrArg (· ^^^ _) (hpad x (n + 3) (by omega)))
  have hleft (x : Words N k) : ports (n + 3) v ys x = rest (padZero (p x)) (turn (ρ x)) := by
    rw [keep_ports hv hy ly]
    exact funext (hrest x)
  have hright (x : Words N k) :
      ports (n + 3) w zs x = BCZ.right (padZero (p x)) (turn (ρ x)) := by
    rw [keep_ports hw hzs lz]
    funext i
    change BCZ.read v zs x i = _
    rw [tp.read, hpivot, hrest]
    rfl
  -- Split the probes.
  obtain ⟨C, R, h₁, hC, hR, cr⟩ := split_region s v f P hp
  obtain ⟨A, S, h₂, hA', hS, as'⟩ := split_region v w f R hR
  obtain ⟨B, M, h₃, hB', hM, bm⟩ := split_region w q f S hS
  have hm (j) (hj : j ∈ M) : j ∈ ws := by
    rcases hM j hj with h | h
    · exact tm.gate j h.1 h.2
    · rw [hf.rand, Nat.add_zero] at h
      exact (Nat.not_lt_of_ge h.1 h.2).elim
  have hd (j) (hj : j ∈ O ∪ M) : j ∈ ws := (Finset.mem_union.mp hj).elim (ho j) (hm j)
  obtain ⟨U, V, hU, hV, hu', hv', huv', sel⟩ := tm.select (O ∪ M) hd
  have duv := Finset.card_union_le O M
  obtain ⟨qa, hqa, simA⟩ := simulate_branch (m := n + 1) (by omega) call v w ys as
    (huv.valid hz) vzv (hv.keep hy) ly hr₁ ew A U hA' hU
  obtain ⟨qb, hqb, simB⟩ := simulate_branch (m := n + 1) (by omega) call w q zs bs
    (hw.valid (huv.valid hz)) vzw (hw.keep hzs) lz hr₂ eq B V hB' hV
  -- Classify the local probes.
  let Mask (j : WireId) : Prop := ∀ x y : Words N k, ρ x = ρ y → valAt v x j = valAt v y j
  let Tail (j : WireId) (i : Fin (n + 3)) : Prop := ∀ x y : Words N k,
    pivot (padZero (p x)) (turn (ρ x)) = pivot (padZero (p y)) (turn (ρ y)) →
    rest (padZero (p x)) (turn (ρ x)) i = rest (padZero (p y)) (turn (ρ y)) i →
      valAt v x j = valAt v y j
  have classify (j : WireId) : ∃ i : Fin (n + 3), j ∈ C → Mask j ∨ Tail j i := by
    by_cases hj : j ∈ C
    · rcases hC j hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · by_cases early : j < N + u.size
        · rcases tr.gate j h₁ early with ⟨i, h⟩ | h
          · have hval (x) : valAt v x j = BCZ.read u (a :: ys) x i := by
              rw [hv.old _ _ early, h x, tr.item]
            cases i using Fin.cases with
            | zero =>
              refine ⟨0, fun _ => Or.inr fun x y hxy _ => ?_⟩
              rw [hval, hval]
              exact (hpivot x).trans (hxy.trans (hpivot y).symm)
            | succ i =>
              refine ⟨i.castSucc, fun _ => Or.inr fun x y _ hxy => ?_⟩
              rw [hval, hval]
              exact (hrest x i.castSucc).trans (hxy.trans (hrest y i.castSucc).symm)
          · refine ⟨0, fun _ => Or.inl fun x y hxy => ?_⟩
            rw [hv.old _ _ early, hv.old _ _ early]
            refine h x y ?_ hxy
            rw [hpad x _ (by omega), hpad y _ (by omega)]
            exact (padZero_last (p x)).trans (padZero_last (p y)).symm
        · obtain ⟨i, h⟩ := tp.gate j (Nat.le_of_not_lt early) h₂
          refine ⟨i, fun _ => Or.inr fun x y hxy hxy' => h x y ?_ ?_⟩
          · rw [hpivot, hpivot]
            exact hxy
          · rw [hrest, hrest]
            exact hxy'
      · exact ⟨0, fun _ => Or.inl fun x y hxy => rand_eq huv cv (by omega) h₁ h₂ hxy⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose slot hslot using classify
  let L := C.filter Mask
  let T := (C.filter fun j => ¬ Mask j).image slot
  have hLT : L.card + T.card ≤ C.card :=
    (Nat.add_le_add_left Finset.card_image_le _).trans_eq
      (Finset.card_filter_add_card_filter_not (s := C) Mask)
  let K (a b : Words (n + 3) k) (ρ σ : Words (n + 3) k) : Prop := (L.Nonempty → ρ = σ) ∧
    TailMatch T (padZero a) (padZero b) (turn ρ) (turn σ)
  obtain ⟨S', hS', sol⟩ : ∃ S : Finset (Fin (n + 3)),
      (P.card + O.card < n + 3 → S.card ≤ P.card) ∧
      ∀ x y : Words (n + 3) k, (∀ i ∈ S, x i = y i) →
        ∃ d : Equiv.Perm (Words (n + 3) k), ∀ ρ, K x y ρ (d ρ) ∧
          Match qa (rest (padZero x) (turn ρ)) (rest (padZero y) (turn (d ρ))) ∧
          Match qb (BCZ.right (padZero x) (turn ρ)) (BCZ.right (padZero y) (turn (d ρ))) := by
    by_cases h : P.card + O.card < n + 3
    · obtain ⟨S', hS', sol⟩ := solve_level (n := n + 2) (p := P.card) (o := O.card)
        (a := A.card) (b := B.card) (u := U.card) (v := V.card) (e := M.card) k L T qa qb
        (by omega) (by omega) (by omega) (hu'.trans duv) (hv'.trans duv) (by omega) hqa hqb
      exact ⟨S', fun _ => hS', fun x y hxy => (sol x y hxy).imp fun d hd ρ =>
        ⟨⟨(hd ρ).1, (hd ρ).2.1⟩, (hd ρ).2.2⟩⟩
    · refine ⟨Finset.univ, fun h' => (h h').elim, fun x y hxy => ⟨Equiv.refl _, ?_⟩⟩
      have hh : x = y := funext fun i => hxy i (Finset.mem_univ _)
      subst y
      refine fun ρ => ⟨⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩
      · cases qa <;> simp [Match]
      · cases qb <;> simp [Match]
  refine ⟨S', hS', Sim.seq (l := n + 3) (v := v) (w := w) (ys := ys) (zs := zs) (t₁ := w)
    (t₂ := q) (fun a ρ => rest (padZero a) (turn ρ)) (fun a ρ => BCZ.right (padZero a) (turn ρ))
    K hr cv cw hleft hright sol simA simB fun x y hK hax hbx => ?_⟩
  have merged := sel x y (by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · rw [hq.old _ _ (hA j (hU j h)), hq.old _ _ (hA j (hU j h))]
      exact hax j (Finset.mem_union_right _ h)
    · exact hbx j (Finset.mem_union_right _ h))
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · rcases cr j hj with h | h
    · have hvalid := region_bound (hC _ h) (by omega)
      have step := (hw.trans hq).trans hf
      rw [step.old _ _ hvalid, step.old _ _ hvalid]
      by_cases hmask : Mask j
      · exact hmask x y (hK.1 ⟨j, Finset.mem_filter.mpr ⟨h, hmask⟩⟩)
      · obtain ⟨h₀, h₁⟩ := hK.2 (slot j)
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h, hmask⟩))
        exact (hslot j h).resolve_left hmask x y h₀ h₁
    rcases as' j h with h | h
    · have hvalid := region_bound (hA' _ h) (by omega)
      have step := hq.trans hf
      rw [step.old _ _ hvalid, step.old _ _ hvalid]
      exact hax j (Finset.mem_union_left _ h)
    rcases bm j h with h | h
    · have hvalid := region_bound (hB' _ h) (by omega)
      rw [hf.old _ _ hvalid, hf.old _ _ hvalid]
      exact hbx j (Finset.mem_union_left _ h)
    · exact merged j (Finset.mem_union_right _ h)
  · exact merged j (Finset.mem_union_left _ hj)

/-- Each call of `C n` for two or more shares has a simulator. -/
theorem simulate_cm (k N base : ℕ) (z : WireId) (n : ℕ) : SecureCall k N base z (n + 2) := by
  induction n with
  | zero =>
    intro s t xs ds _ _ hx hl hr e P O hp ho
    exact simulate_two s t z xs ds hx hl hr e P O hp ho
  | succ n ih => exact simulate_level ih

end Masking.Coron
