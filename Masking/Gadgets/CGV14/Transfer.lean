/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Execution
public import Masking.Gadgets.Coron17.Simulation

/-!
# Composition of simulators for parts of a program

A part of a program goes from the state `s` to the state `t`. It uses `r` random values.
The statement `Masking.CGV.Transfer base s t r A B` compares two executions of the part.
If the two executions agree on the wires in `A` before the part, then a permutation of the `r`
random values makes them agree on the wires in `B` after the part. Thus the wires in `A` are
sufficient to simulate the wires in `B`.

* `Masking.CGV.Transfer.seq`: two parts one after the other.
* `Masking.CGV.Transfer.frame`: a part does not change the old wires.
* `Masking.CGV.Transfer.deterministic`: a part with no random values.

The theorem `Masking.CGV.secure_top` in the module `Masking.Gadgets.CGV14.Circuit` gives the result
for a complete circuit.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k N base n r : ℕ}

/-! ### Data that is known before a part starts -/

/-- Two input vectors agree on the inputs and on the random values that the program used. -/
def Past (base : ℕ) (s : Word.State k N) (x y : Words N k) : Prop :=
  ∀ i : Fin N, i.val < base + s.nextRand → x i = y i

/-- The values of the wires do not depend on the random values that the program did not use. -/
def Known (base : ℕ) (s : Word.State k N) (xs : List WireId) : Prop :=
  ∀ j ∈ xs, j < N + s.size ∧ ∀ x y, Past base s x y → valAt s x j = valAt s y j

/-- Known wires are valid. -/
theorem Known.valid {s : Word.State k N} {xs : List WireId} (h : Known base s xs) : Valid s xs :=
  fun j hj => (h j hj).1

/-- Agreement at a later state gives agreement at an earlier state. -/
theorem Past.mono {s t : Word.State k N} {g l d : ℕ} (h : Step s t g l d) {x y : Words N k}
    (hx : Past base t x y) : Past base s x y := by
  intro i hi
  refine hx i ?_
  rw [h.rand]
  omega

/-- Known wires stay known when the program grows. -/
theorem Known.keep {s t : Word.State k N} {g l d : ℕ} {xs : List WireId} (h : Step s t g l d)
    (hx : Known base s xs) : Known base t xs := by
  intro j hj
  obtain ⟨hv, he⟩ := hx j hj
  refine ⟨h.valid hv, fun x y hxy => ?_⟩
  rw [h.old _ _ hv, h.old _ _ hv]
  exact he x y (hxy.mono h)

/-- The values of known shares are equal for two input vectors that agree on the past. -/
theorem Known.read {s : Word.State k N} {xs : List WireId} (h : Known base s xs)
    (hl : xs.length = n) {x y : Words N k} (hxy : Past base s x y) (i : Fin n) :
    BCZ.read s xs x i = BCZ.read s xs y i := by
  have hi : i.val < xs.length := i.isLt.trans_eq hl.symm
  rw [read_get _ _ _ _ hi, read_get _ _ _ _ hi]
  exact (h _ (List.getElem_mem hi)).2 x y hxy

/-- Make `Known` from the values of the shares. -/
theorem known_of_read {s : Word.State k N} {xs : List WireId} (hv : Valid s xs)
    (hl : xs.length = n)
    (h : ∀ x y, Past base s x y → ∀ i : Fin n, BCZ.read s xs x i = BCZ.read s xs y i) :
    Known base s xs := by
  intro j hj
  refine ⟨hv j hj, fun x y hxy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have e := h x y hxy ⟨i, hi.trans_eq hl⟩
  rwa [read_get _ _ _ _ hi, read_get _ _ _ _ hi] at e

/-- A wire with a constant value. -/
theorem known_const {s : Word.State k N} {xs : List WireId} {v : BitVec k}
    (h : ∀ j ∈ xs, j < N + s.size ∧ ∀ x, valAt s x j = v) : Known base s xs :=
  fun j hj => ⟨(h j hj).1, fun x y _ => ((h j hj).2 x).trans ((h j hj).2 y).symm⟩

/-- The random values of a part that is complete are known. -/
theorem past_masks {s t : Word.State k N} {g d : ℕ} (h : Step s t g r d)
    (hr : base + t.nextRand ≤ N) {x y : Words N k} (hxy : Past base t x y) :
    masks r base s x = masks r base s y := by
  have e := h.rand
  funext i
  have hi : base + s.nextRand + i.val < N := by omega
  unfold masks
  rw [valAt_input s x _ hi, valAt_input s y _ hi]
  exact hxy _ (by change base + s.nextRand + i.val < _; omega)

/-! ### Selected shares -/

/-- The wires of the shares with an index in `S`. -/
def pick (xs : List WireId) (S : Finset (Fin n)) : Finset WireId :=
  S.image fun i => xs.getD i.val 0

/-- The wire of a selected share. -/
theorem mem_pick {xs : List WireId} {S : Finset (Fin n)} {i : Fin n} (h : i ∈ S) :
    xs.getD i.val 0 ∈ pick xs S := Finset.mem_image_of_mem _ h

/-- A selected wire is an element of the list. -/
theorem pick_mem {xs : List WireId} (hl : xs.length = n) {S : Finset (Fin n)} {j : WireId}
    (h : j ∈ pick xs S) : j ∈ xs := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  have hi : i.val < xs.length := i.isLt.trans_eq hl.symm
  change xs.getD i.val 0 ∈ xs
  rw [← List.getElem_eq_getD (h := hi)]
  exact List.getElem_mem hi

/-! ### The relation between the wires before and after a part -/

/-- Agreement on the wires in `A` before the part gives agreement on the wires in `B` after the
part, for a permutation of the `r` random values of the part. -/
structure Transfer (base : ℕ) (s t : Word.State k N) (r : ℕ) (A B : Finset WireId) : Prop where
  step : ∃ g d, Step s t g r d
  room : base + t.nextRand ≤ N
  valid : ∀ j ∈ B, j < N + t.size
  solve : ∀ a b : Words N k, (∀ j ∈ A, valAt s a j = valAt s b j) →
    ∃ d : Equiv.Perm (Words r k), ∀ x y : Words N k, Past base s x a → Past base s y b →
      masks r base s y = d (masks r base s x) → ∀ j ∈ B, valAt t x j = valAt t y j

namespace Transfer

variable {s t u : Word.State k N} {A B C D : Finset WireId}

/-- More wires before the part and less wires after the part. -/
theorem mono (h : Transfer base s t r A B) (hA : A ⊆ C) (hB : D ⊆ B) :
    Transfer base s t r C D where
  step := h.step
  room := h.room
  valid := fun j hj => h.valid j (hB hj)
  solve := fun a b hab => (h.solve a b fun j hj => hab j (hA hj)).imp
    fun _ hd x y hx hy hm j hj => hd x y hx hy hm j (hB hj)

/-- Remove wires with a constant value. -/
theorem remove (h : Transfer base s t r A B)
    (hA : ∀ j ∈ A, j ∈ C ∨ ∃ v, ∀ x, valAt s x j = v) : Transfer base s t r C B where
  step := h.step
  room := h.room
  valid := h.valid
  solve := fun a b hab => h.solve a b fun j hj => by
    rcases hA j hj with h | ⟨v, hv⟩
    · exact hab j h
    · rw [hv, hv]

/-- The old wires keep their values. -/
theorem frame (h : Transfer base s t r A B) (K : Finset WireId) {xs : List WireId}
    (hx : Known base s xs) (hK : ∀ j ∈ K, j ∈ xs) : Transfer base s t r (A ∪ K) (B ∪ K) where
  step := h.step
  room := h.room
  valid := fun j hj => by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact h.valid j hj
    · obtain ⟨g, d, st⟩ := h.step
      exact st.valid (hx j (hK j hj)).1
  solve := fun a b hab => by
    obtain ⟨d, hd⟩ := h.solve a b fun j hj => hab j (Finset.mem_union_left _ hj)
    refine ⟨d, fun x y hxa hyb hm j hj => ?_⟩
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hd x y hxa hyb hm j hj
    · obtain ⟨g, e, st⟩ := h.step
      obtain ⟨hv, he⟩ := hx j (hK j hj)
      rw [st.old _ _ hv, st.old _ _ hv, he x a hxa, he y b hyb]
      exact hab j (Finset.mem_union_right _ hj)

/-- Replace a block of random values. -/
private def update (base c r : ℕ) (a : Words N k) (m : Words r k) : Words N k := fun i =>
  if h : base + c ≤ i.val ∧ i.val < base + c + r then m ⟨i.val - (base + c), by omega⟩ else a i

private theorem split_two {r₁ r₂ : ℕ} (hr : base + s.nextRand + (r₁ + r₂) ≤ N)
    (hu : u.nextRand = s.nextRand + r₁) :
    ∃ e : Words (r₁ + r₂) k ≃ Words r₁ k × Words r₂ k,
      ∀ x, e (masks (r₁ + r₂) base s x) = (masks r₁ base s x, masks r₂ base u x) := by
  refine ⟨(Fin.appendEquiv r₁ r₂).symm, fun x => ?_⟩
  refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
  change valAt s x (base + s.nextRand + (r₁ + i.val)) = valAt u x (base + u.nextRand + i.val)
  have hi : i.val < r₂ := i.isLt
  have h₁ : base + s.nextRand + (r₁ + i.val) < N := by omega
  have h₂ : base + u.nextRand + i.val < N := by omega
  rw [valAt_input s x _ h₁, valAt_input u x _ h₂]
  exact congrArg x (Fin.ext (by simp [hu, Nat.add_assoc]))

/-- Two parts one after the other. The wires in `B` stay in the result. -/
theorem seq {r₁ r₂ : ℕ} (h₁ : Transfer base s u r₁ A B) (h₂ : Transfer base u t r₂ C D)
    (hC : C ⊆ B) : Transfer base s t (r₁ + r₂) A (B ∪ D) := by
  obtain ⟨g₁, d₁, st₁⟩ := h₁.step
  obtain ⟨g₂, d₂, st₂⟩ := h₂.step
  have c₁ := st₁.rand
  have c₂ := st₂.rand
  have rt := h₂.room
  obtain ⟨e, he⟩ := split_two (k := k) (base := base) (s := s) (u := u) (r₁ := r₁) (r₂ := r₂)
    (by omega) c₁
  refine ⟨⟨_, _, st₁.trans st₂⟩, rt, fun j hj => ?_, fun a b hab => ?_⟩
  · exact (Finset.mem_union.mp hj).elim (fun h => st₂.valid (h₁.valid j h)) (h₂.valid j)
  obtain ⟨d, hd⟩ := h₁.solve a b hab
  let up (c : Words N k) (m : Words r₁ k) := update base s.nextRand r₁ c m
  have up_past (c m) : Past base s (up c m) c := by
    intro i hi
    simp only [up, update]
    rw [dite_eq_right (by omega)]
  have up_masks (c m) : masks r₁ base s (up c m) = m := by
    funext i
    have hi : base + s.nextRand + i.val < N := by omega
    unfold masks
    rw [valAt_input s _ _ hi]
    simp only [up, update]
    rw [dite_eq_left (by omega)]
    exact congrArg m (Fin.ext (by simp))
  have past (c x : Words N k) (hx : Past base s x c) :
      Past base u x (up c (masks r₁ base s x)) := by
    intro i hi
    by_cases h : i.val < base + s.nextRand
    · rw [hx i h, up_past c _ i h]
    · simp only [up, update]
      rw [dite_eq_left (by omega)]
      have hi' : base + s.nextRand + (i.val - (base + s.nextRand)) < N := by omega
      unfold masks
      rw [valAt_input s x _ hi']
      exact congrArg x (Fin.ext (by simp; omega))
  have choose₂ (m : Words r₁ k) := h₂.solve (up a m) (up b (d m)) fun j hj =>
    hd (up a m) (up b (d m)) (up_past _ _) (up_past _ _) (by rw [up_masks, up_masks]) j (hC hj)
  let f := d.prodShear fun m => (choose₂ m).choose
  refine ⟨e.trans (f.trans e.symm), fun x y hx hy hxy => ?_⟩
  have hf : e (masks _ base s y) = f (e (masks _ base s x)) := by
    rw [hxy]
    exact e.apply_symm_apply _
  rw [he, he] at hf
  have m₁ : masks r₁ base s y = d (masks r₁ base s x) := congrArg Prod.fst hf
  have m₂ := congrArg Prod.snd hf
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · rw [st₂.old _ _ (h₁.valid j hj), st₂.old _ _ (h₁.valid j hj)]
    exact hd x y hx hy m₁ j hj
  · refine (choose₂ (masks r₁ base s x)).choose_spec x y (past a x hx) ?_ m₂ j hj
    rw [← m₁]
    exact past b y hy

/-- A part with no random values. The old wires in `A` give the values of the wires in `B`. The gates
of the part can be linear or not linear. -/
theorem deterministic {g d : ℕ} (st : Step s t g 0 d) (hr : base + s.nextRand ≤ N) {xs : List WireId}
    (hx : Known base s xs) (hA : ∀ j ∈ A, j ∈ xs) (hB : ∀ j ∈ B, j < N + t.size)
    (h : ∀ x y : Words N k, (∀ j ∈ A, valAt s x j = valAt s y j) →
      ∀ j ∈ B, valAt t x j = valAt t y j) : Transfer base s t 0 A B where
  step := ⟨g, d, st⟩
  room := by rw [st.rand]; exact hr
  valid := hB
  solve := fun a b hab => ⟨Equiv.refl _, fun x y hxa hyb _ => h x y fun j hj => by
    rw [(hx j (hA j hj)).2 x a hxa, (hx j (hA j hj)).2 y b hyb]
    exact hab j hj⟩

end Transfer

end Masking.CGV
