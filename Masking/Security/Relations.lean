/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Notions

/-!
# Relations between the security notions

## Main statements

* `Masking.IsSNI.isNI`: strong non-interference gives non-interference.
* `Masking.IsPINI.isNI`: probe-isolating non-interference gives non-interference.
* `Masking.IsNI.isProbingSecure`: non-interference and a private encoding give probing security.
* `Masking.IsNI.mono` and the related statements: each notion is monotone in the order `t`.
* `Masking.isNI_of_share_local`: a gadget in which each wire uses at most one share of each
  input is non-interfering for each order.
* `Masking.isPINI_of_index_local`: for a fixed tape, each wire uses at most one index
  across all inputs. If output position `j` has index `j`, this gives PINI at every order.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R W : Type*}

/-- Independent draws give a product of the individual counts. -/
theorem count_pi [Fintype ι] [DecidableEq ι] {A B : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (B i)]
    (f : ∀ i, A i → B i) (v : ∀ i, B i) :
    count (fun (a : ∀ i, A i) i => f i (a i)) v = ∏ i, count (f i) (v i) := by
  unfold count
  rw [← Fintype.card_piFinset]
  congr 1
  ext a
  simp [funext_iff]

/-- Independent draws preserve equality of distributions in each coordinate. -/
theorem sameDist_pi [Fintype ι] [DecidableEq ι] {A A' B : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)] [∀ i, DecidableEq (B i)]
    {f : ∀ i, A i → B i} {g : ∀ i, A' i → B i}
    (h : ∀ i, SameDist (f i) (g i)) :
    SameDist (fun (a : ∀ i, A i) i => f i (a i)) (fun (a : ∀ i, A' i) i => g i (a i)) := by
  intro v
  rw [count_pi f, count_pi g, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i (v i)

/-- Equal distributions on a common space have equal counts even when the space is empty. -/
theorem SameDist.count_eq [Fintype R] [DecidableEq V] {f g : R → V} (h : SameDist f g)
    (v : V) : count f v = count g v := by
  obtain ⟨e, he⟩ := h.exists_equiv
  rw [show f = g ∘ e from (funext he).symm, count_comp_equiv]

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-! ### Monotonicity in the order -/

omit [DecidableEq W] in
theorem IsNI.mono {G : Gadget ι κ nI nO V R W} {t t' : ℕ} (h : IsNI G t) (ht : t' ≤ t) :
    IsNI G t' :=
  fun P hP => h P (hP.trans ht)

theorem IsSNI.mono {G : Gadget ι κ nI nO V R W} {t t' : ℕ} (h : IsSNI G t) (ht : t' ≤ t) :
    IsSNI G t' :=
  fun P O hP => h P O (hP.trans ht)

theorem IsPINI.mono [Fintype κ] {G : Gadget ι κ n n V R W} {t t' : ℕ} (h : IsPINI G t)
    (ht : t' ≤ t) : IsPINI G t' :=
  fun P A hP => h P A (hP.trans ht)

omit [DecidableEq W] in
theorem IsProbingSecure.mono [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t t' : ℕ}
    (h : IsProbingSecure G enc t) (ht : t' ≤ t) : IsProbingSecure G enc t' :=
  fun P hP => h P (hP.trans ht)

/-- Each gadget is non-interfering for the order zero. -/
theorem isNI_zero (G : Gadget ι κ nI nO V R W) : IsNI G 0 := by
  intro P hP
  refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise ?_⟩
  intro _ _ _ _
  funext w
  exact False.elim (Nat.not_lt_of_ge (Nat.zero_le _) ((Finset.card_erase_lt_of_mem w.2).trans_le hP))

/-- Each gadget is strongly non-interfering for the order zero. -/
theorem isSNI_zero (G : Gadget ι κ nI nO V R W) : IsSNI G 0 := by
  intro P O h
  have hu : (P ∪ G.outWires O).card ≤ 0 := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (G.card_outWires_le O) _).trans h)
  obtain ⟨S, hS, hs⟩ := isNI_zero G _ hu
  exact ⟨S, fun i => (hS i).trans (hu.trans (Nat.zero_le _)), hs⟩

/-! ### Implications -/

omit [DecidableEq W] in
/-- Restrict the simulated observations to a subset of the probed wires. -/
theorem Simulatable.restrict_obs {G : Gadget ι κ nI nO V R W} {P Q : Finset W}
    {S : ι → Finset (Fin nI)} (hs : Simulatable (G.obs Q) S) (h : P ⊆ Q) :
    Simulatable (G.obs P) S :=
  hs.comp (Finset.restrict₂ (π := fun _ => V) h)

/-- Strong non-interference gives non-interference. -/
theorem IsSNI.isNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t) : IsNI G t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h P ∅ (by simpa)
  exact ⟨S, hS, hs.restrict_obs Finset.subset_union_left⟩

/-- Probe-isolating non-interference gives non-interference. -/
theorem IsPINI.isNI [Fintype κ] {G : Gadget ι κ n n V R W} {t : ℕ} (h : IsPINI G t) :
    IsNI G t := by
  intro P hP
  obtain ⟨B, hB, hs⟩ := h P ∅ (by simpa)
  exact ⟨fun _ => ∅ ∪ B, fun _ => by simpa, hs.restrict_obs Finset.subset_union_left⟩

/-- The selected shares and the simulated observations have the same joint distribution
for every secret. -/
theorem Simulatable.joint_sharing [Fintype ι] [DecidableEq ι] [Fintype V]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {obs : (ι → Fin nI → V) → R → Ω} {S : ι → Finset (Fin nI)}
    {enc : Encoding nI V} {t : ℕ} (hs : Simulatable obs S) (hS : ∀ i, (S i).card ≤ t)
    (henc : enc.IsPrivate t) (s s' : ι → V) :
    SameDist (fun p : (∀ i, enc.Sharing (s i)) × R =>
      ((fun i => (S i).restrict (p.1 i).val), obs (fun i => (p.1 i).val) p.2))
      (fun p : (∀ i, enc.Sharing (s' i)) × R =>
      ((fun i => (S i).restrict (p.1 i).val), obs (fun i => (p.1 i).val) p.2)) := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    rw [show s = s' from funext (fun i => isEmptyElim (s i))]
  | inr hV =>
    let : Inhabited V := Classical.inhabited_of_nonempty hV
    obtain ⟨sim, hsim⟩ := (simulatable_iff_exists_simulator _ _).mp hs
    let proj (a : ι → V) (i : ι) (x : enc.Sharing (a i)) := (S i).restrict x.val
    have hp : ∀ i, SameDist (proj s i) (proj s' i) := fun i => henc (S i) (hS i) _ _
    let select (x : ι → Fin nI → V) := fun i => (S i).restrict (x i)
    have he (a : ι → V) := sameDist_bind_congr
      (fun (x : ∀ i, enc.Sharing (a i)) i => (x i).val)
      (g := fun x r => (select x, obs x r)) (g' := fun x r => (select x, sim (select x) r))
      (fun x => (hsim x).comp (Prod.mk (select x)))
    intro v
    rw [(he s).count_eq v, (he s').count_eq v]
    exact (sameDist_pi hp).bind (fun y r => (y, sim y r)) v

/-- Non-interference and a private encoding give probing security. -/
theorem IsNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (hs.joint_sharing (fun i => (hS i).trans hP) henc s s').comp Prod.snd

/-- Strong non-interference and a private encoding give probing security. -/
theorem IsSNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsSNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  exact h.isNI.isProbingSecure henc

/-- The output shares of a strongly non-interfering gadget are simulatable from no input
shares. Thus each set of at most `t` output shares has a distribution that does not depend on
the input shares. -/
theorem IsSNI.simulatable_outputs {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t)
    (O : Finset (κ × Fin nO)) (hO : O.card ≤ t) :
    Simulatable (G.obs (G.outWires O)) (fun _ => ∅) := by
  obtain ⟨S, hS, hs⟩ := h ∅ O (by simpa)
  have he : S = fun _ => ∅ := funext fun i => Finset.card_eq_zero.mp (by simpa using hS i)
  rw [he] at hs
  exact hs.restrict_obs Finset.subset_union_right

/-! ### Sufficient conditions -/

/-- A single internal probe may use one share per input. A single output probe
must need no input shares. -/
theorem isSNI_one_of_wire (G : Gadget ι κ nI nO V R W)
    (hwire : ∀ w, ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ 1) ∧ Simulatable (G.wire w) S)
    (hout : ∀ k j, Simulatable (G.wire (G.out k j)) (fun _ => ∅)) : IsSNI G 1 := by
  have single (w : W) {S : ι → Finset (Fin nI)} (h : Simulatable (G.wire w) S) :
      Simulatable (G.obs {w}) S := by
    have he : G.obs {w} = fun x r (_ : ({w} : Finset W)) => G.wire w x r := by
      funext x r v
      exact congrArg (fun z => G.wire z x r) (Finset.mem_singleton.mp v.property)
    rw [he]
    exact h.comp (fun y _ => y)
  intro P O hP
  by_cases hp : P.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hp
    obtain ⟨S, hS, hs⟩ := hwire w
    have ho : O = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨S, fun i => by simpa using hS i, ?_⟩
    rw [ho, show G.outWires ∅ = ∅ by simp [Gadget.outWires], Finset.union_empty]
    exact single w hs
  · by_cases ho : O.card = 1
    · obtain ⟨⟨k, j⟩, rfl⟩ := Finset.card_eq_one.mp ho
      refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, ?_⟩
      rw [show P = ∅ from Finset.card_eq_zero.mp (by omega), Finset.empty_union,
        show G.outWires {(k, j)} = {G.out k j} by simp [Gadget.outWires]]
      exact single _ (hout k j)
    · exact isSNI_zero G P O (by omega)

omit [DecidableEq W] in
/-- To prove first-order probing security, compare the distribution of each wire. -/
theorem isProbingSecure_one_of_wire [Fintype ι] [DecidableEq ι] [Fintype V]
    (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)
    (hwire : ∀ (w : W) (s s' : ι → V),
      SameDist (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.wire w (fun i => (p.1 i).1) p.2)
        (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.wire w (fun i => (p.1 i).1) p.2)) :
    IsProbingSecure G enc 1 := by
  intro P hP s s'
  by_cases hp : P.card = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hp
    have he : G.obs {w} = fun x r (_ : ({w} : Finset W)) => G.wire w x r := by
      funext x r v
      exact congrArg (fun z => G.wire z x r) (Finset.mem_singleton.mp v.property)
    rw [he]
    exact (hwire w s s').comp (fun y _ => y)
  · have he (x : ι → Fin nI → V) (r : R) (v : P → V) : G.obs P x r = v := by
      funext w
      have := Finset.card_pos.mpr ⟨w.val, w.property⟩
      omega
    intro v
    have hc (a : ι → V) : count (fun p : ((i : ι) → enc.Sharing (a i)) × R =>
        G.obs P (fun i => (p.1 i).1) p.2) v = Fintype.card (((i : ι) → enc.Sharing (a i)) × R) :=
      congrArg Finset.card (Finset.filter_eq_self.mpr fun _ _ => he _ _ v)
    rw [hc s, hc s', Nat.mul_comm]

/-- A gadget in which each wire uses at most one share of each input is non-interfering for
each order. -/
theorem isNI_of_share_local (G : Gadget ι κ nI nO V R W)
    (h : ∀ w, ∃ s : ι → Finset (Fin nI), (∀ i, (s i).card ≤ 1) ∧
      ∀ x x', AgreeOn s x x' → ∀ r, G.wire w x r = G.wire w x' r)
    (t : ℕ) : IsNI G t := by
  intro P hP
  clear hP
  suffices ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ P.card) ∧
      ∀ w ∈ P, ∀ x x', AgreeOn S x x' → ∀ r, G.wire w x r = G.wire w x' r by
    obtain ⟨S, hS, hs⟩ := this
    exact ⟨S, hS, simulatable_of_pointwise fun x x' hx r =>
      funext fun w => hs w.val w.property x x' hx r⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => le_rfl, by simp⟩
  | @insert w P hw ih =>
    obtain ⟨S, hS, hs⟩ := ih
    obtain ⟨T, hT, ht⟩ := h w
    refine ⟨fun i => S i ∪ T i, ?_, ?_⟩
    · intro i
      rw [Finset.card_insert_of_notMem hw]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hS i) (hT i))
    · intro v hv x x' hx
      obtain ⟨hxS, hxT⟩ := (agreeOn_union S T x x').mp hx
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ht x x' hxT
      · exact hs v hv x x' hxS

/-- Assign each wire an index. For a fixed tape its value may use only shares at that
index. Each output wire must satisfy `idx (G.out k j) = j`. This gives PINI at every order. -/
theorem isPINI_of_index_local [Fintype κ] (G : Gadget ι κ n n V R W) (idx : W → Fin n)
    (hwire : ∀ w x x', (∀ i, x i (idx w) = x' i (idx w)) → ∀ r, G.wire w x r = G.wire w x' r)
    (hout : ∀ k j, idx (G.out k j) = j) (t : ℕ) : IsPINI G t := by
  intro P A _
  refine ⟨P.image idx, Finset.card_image_le, simulatable_of_pointwise ?_⟩
  intro x x' hx r
  funext w
  apply hwire
  intro i
  apply hx i
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  · obtain ⟨⟨k, j⟩, hj, hw⟩ := Finset.mem_image.mp hw
    rw [← hw, hout]
    exact Finset.mem_union_left _ (Finset.mem_product.mp hj).2

/-- The gadget that has only its input wires is probe-isolating non-interfering for each
order. -/
theorem isPINI_wiring [Fintype ι] [DecidableEq ι] (t : ℕ) :
    IsPINI (Gadget.wiring ι n V) t := by
  exact isPINI_of_index_local _ Prod.snd (fun w _ _ h _ => h w.1) (fun _ _ => rfl) t

/-- The gadget that has only its input wires is non-interfering for each order. -/
theorem isNI_wiring [DecidableEq ι] (t : ℕ) : IsNI (Gadget.wiring ι n V) t := by
  apply isNI_of_share_local
  intro w
  refine ⟨fun i => if i = w.1 then {w.2} else ∅, ?_, ?_⟩
  · intro i
    by_cases hi : i = w.1 <;> simp [hi]
  · exact fun _ _ h _ => h w.1 w.2 (by simp)

end Masking
