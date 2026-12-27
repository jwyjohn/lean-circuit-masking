/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Simulation

/-!
# Simulators for the CGV14 algorithms

The proofs start at the last part of a program and go to the first part. Each step collects the
shares that the later parts need.

The set `P` has the probes in the part, and the set `O` has the indices of the output shares.

* `Masking.CGV.sim_carry`: the loop of the secure addition for `n` shares, if `|P| + |O| < n`.
* `Masking.CGV.sim_secAdd`: the secure addition for `n` shares. If `|P| + |O| < n`, then the
  simulator needs at most `|P| + |O|` shares of each input.
* `Masking.CGV.sim_addAll`: the chain of secure additions for `n + 1` shares, if
  `|P| + |O| < n + 1`.
* `Masking.CGV.sim_a2b`: the conversion for `n + 1` shares. If `|P| + |O| < n + 1`, then the
  simulator needs at most `|P|` input shares. The probes in `P` are in the part. The theorem
  `Masking.cgvA2B_isSNI` adds the direct probes on the input shares.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k N base n : ℕ} {z : WireId}

/-- The wires of the shares in a union of two sets. -/
theorem pick_union (xs : List WireId) (S T : Finset (Fin n)) :
    pick xs (S ∪ T) = pick xs S ∪ pick xs T := Finset.image_union _ _

/-- The empty part. -/
theorem Transfer.refl {s : Word.State k N} {xs : List WireId} (hx : Known base s xs)
    (hr : base + s.nextRand ≤ N) {A : Finset WireId} (hA : ∀ j ∈ A, j ∈ xs) :
    Transfer base s s 0 A A :=
  Transfer.deterministic (Step.refl s) hr hx hA (fun j hj => (hx j (hA j hj)).1) fun _ _ h => h

/-- Write the number of random values in a different form. -/
theorem Transfer.cast {s t : Word.State k N} {r r' : ℕ} {A B : Finset WireId}
    (h : Transfer base s t r A B) (e : r = r') : Transfer base s t r' A B := e ▸ h

/-- The empty part has no probes. -/
theorem region_empty {s : Word.State k N} {P : Finset WireId} (h : ∀ j ∈ P, Region base s s j) :
    P = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  rcases h j hj with h | h
  · exact Nat.not_lt_of_ge h.1 h.2
  · exact Nat.not_lt_of_ge h.1 h.2

/-- Two lists of known wires. -/
theorem Known.append {s : Word.State k N} {xs ys : List WireId} (hx : Known base s xs)
    (hy : Known base s ys) : Known base s (xs ++ ys) :=
  fun j hj => (List.mem_append.mp hj).elim (hx j) (hy j)

/-! ### The loop of the secure addition -/

/-- The loop and its simulator. -/
theorem sim_carry (m : ℕ) (s : Word.State k N) (us as ws : List WireId) (hu : Known base s us)
    (ha : Known base s as) (hw : Known base s ws) (lu : us.length = n) (la : as.length = n)
    (lw : ws.length = n) (hr : base + s.nextRand + m * (n * (n - 1) / 2) ≤ N) :
    ∃ zs t, secCarryM base as ws m us s = (zs, t) ∧
      Step s t (m * (iswGates n + 2 * n)) (m * (n * (n - 1) / 2)) (m * (n * n)) ∧
      Known base t zs ∧ zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ U A W : Finset (Fin n), A.card ≤ P.card ∧
          (U ∪ W).card ≤ P.card + O.card ∧
          Transfer base s t (m * (n * (n - 1) / 2)) (pick us U ∪ pick as A ∪ pick ws W)
            (P ∪ pick zs O) := by
  induction m generalizing s us with
  | zero =>
    refine ⟨us, s, rfl, by simpa using Step.refl s, hu, lu, fun P O hp _ => ?_⟩
    refine ⟨O, ∅, ∅, by simp, by simp, ?_⟩
    rw [region_empty hp]
    have h : Transfer base s s 0 (pick us O) (pick us O) :=
      Transfer.refl hu (by omega) fun j hj => pick_mem lu hj
    exact (h.mono (by simp [pick]) (by simp)).cast (Nat.zero_mul _).symm
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨ps, p, ep, hp, kp, lp, sp⟩ := sim_isw (base := base) s us as hu ha lu la (by omega)
    obtain ⟨qs, q, eq, hq, kq, lq, sq⟩ :=
      sim_xorShares (base := base) p ps ws kp (hw.keep hp) lp lw (by rw [hp.rand]; omega)
    have hpq := hp.trans hq
    obtain ⟨rs, r, er, hr', kr, lr, sr⟩ :=
      sim_shlShares (base := base) q qs kq lq (by rw [hpq.rand]; omega)
    have hs := hpq.trans hr'
    obtain ⟨zs, t, et, ht, kz, lz, st⟩ :=
      ih r rs kr (ha.keep hs) (hw.keep hs) lr (by rw [hs.rand]; omega)
    refine ⟨zs, t, (carry_run ep eq er).trans et,
      (hs.trans ht).cast (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega)
        (by rw [Nat.succ_mul m]; omega), kz, lz, fun P O hP hc => ?_⟩
    obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s p t P hP
    obtain ⟨P₂, R₂, c₂, h₂, hR₂, m₂⟩ := split_region p q t R₁ hR₁
    obtain ⟨P₃, P₄, c₃, h₃, h₄, m₃⟩ := split_region q r t R₂ hR₂
    obtain ⟨U, A, W, cA, cU, t₄⟩ := st P₄ O h₄ (by omega)
    obtain ⟨L₃, cL₃, t₃⟩ := sr P₃ U h₃
    obtain ⟨L₂, cL₂, t₂⟩ := sq P₂ (U ∪ L₃) h₂
    have cV : (U ∪ W).card + (U ∪ L₃ ∪ L₂).card ≤ (U ∪ W).card + (U.card + L₃.card + L₂.card) :=
      Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
    have cU' : U.card ≤ (U ∪ W).card := Finset.card_le_card Finset.subset_union_left
    obtain ⟨S, T, cS, cT, t₁⟩ := sp P₁ (U ∪ L₃ ∪ L₂) h₁ (by omega)
    let K := pick as A ∪ pick ws W
    have hK : ∀ j ∈ K, j ∈ as ++ ws := fun j hj => (Finset.mem_union.mp hj).elim
      (fun h => List.mem_append_left _ (pick_mem la h))
      (fun h => List.mem_append_right _ (pick_mem lw h))
    have hK' : ∀ j ∈ K ∪ pick ws (U ∪ L₃ ∪ L₂), j ∈ as ++ ws := fun j hj =>
      (Finset.mem_union.mp hj).elim (hK j) fun h => List.mem_append_right _ (pick_mem lw h)
    have kaw := ha.append hw
    have f₁ := t₁.frame (K ∪ pick ws (U ∪ L₃ ∪ L₂)) kaw hK'
    have f₂ := t₂.frame K (kaw.keep hp) hK
    have f₃ := t₃.frame K (kaw.keep hpq) hK
    have g₃ := f₃.seq t₄ (by
      intro j hj
      simp only [K, Finset.mem_union] at hj ⊢
      grind)
    have g₂ := f₂.seq g₃ (by
      intro j hj
      simp only [K, Finset.mem_union] at hj ⊢
      grind)
    have g₁ := f₁.seq g₂ (by
      intro j hj
      simp only [K, Finset.mem_union] at hj ⊢
      grind)
    refine ⟨S, A ∪ T, W ∪ (U ∪ L₃ ∪ L₂), ?_, ?_, (g₁.mono ?_ ?_).cast
      (by rw [Nat.succ_mul m]; omega)⟩
    · have := Finset.card_union_le A T
      omega
    · have sub : S ∪ (W ∪ (U ∪ L₃ ∪ L₂)) ⊆ S ∪ (U ∪ W) ∪ L₃ ∪ L₂ := by
        intro j hj
        simp only [Finset.mem_union] at hj ⊢
        grind
      have e₁ := Finset.card_le_card sub
      have e₂ := Finset.card_union_le (S ∪ (U ∪ W) ∪ L₃) L₂
      have e₃ := Finset.card_union_le (S ∪ (U ∪ W)) L₃
      have e₄ := Finset.card_union_le S (U ∪ W)
      omega
    · intro j hj
      rw [pick_union as, pick_union ws]
      simp only [K, Finset.mem_union] at hj ⊢
      grind
    · intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · have := m₁ j h
        have := m₂ j
        have := m₃ j
        simp only [Finset.mem_union]
        grind
      · simp only [Finset.mem_union]
        grind

/-! ### The secure addition -/

/-- The secure addition and its simulator. -/
theorem sim_secAdd (s : Word.State k N) (xs ys : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Known base s xs) (hy : Known base s ys)
    (lx : xs.length = n) (ly : ys.length = n) (hr : base + s.nextRand + secAddRand n k ≤ N) :
    ∃ zs t, secAddM base z xs ys s = (zs, t) ∧
      Step s t (secAddGates n k) (secAddRand n k) (secAddAnds n k) ∧ Known base t zs ∧
      zs.length = n ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧
          Y.card ≤ P.card + O.card ∧
          Transfer base s t (secAddRand n k) (pick xs X ∪ pick ys Y) (P ∪ pick zs O) := by
  unfold secAddRand at hr
  obtain ⟨ws, p, ep, hp, kw, lw, sp⟩ := sim_isw (base := base) s xs ys hx hy lx ly (by omega)
  obtain ⟨as, q, eq, hq, ka, la, sq⟩ := sim_xorShares (base := base) p xs ys (hx.keep hp)
    (hy.keep hp) lx ly (by rw [hp.rand]; omega)
  have hpq := hp.trans hq
  have vz' (x) : valAt q x z = 0 := (hpq.old _ _ hz).trans (vz x)
  have zero : ∀ j ∈ List.replicate xs.length z, j < N + q.size ∧ ∀ x, valAt q x j = 0 := by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hpq.valid hz, vz'⟩
  have l₀ : (List.replicate xs.length z).length = n := by simpa using lx
  obtain ⟨us, r, er, hr', ku, lu, sr⟩ := sim_carry (base := base) (k - 1) q _ as ws
    (known_const zero) ka (kw.keep hq) l₀ la lw (by rw [hpq.rand]; omega)
  have hs := hpq.trans hr'
  obtain ⟨zs, t, et, ht, kz, lz, st⟩ := sim_xorShares (base := base) r as us (ka.keep hr') ku
    la lu (by rw [hs.rand]; omega)
  refine ⟨zs, t, secAdd_run ep eq er et, (hs.trans ht).cast ?_ ?_ ?_, kz, lz,
    fun P O hP hc => ?_⟩
  · unfold secAddGates
    omega
  · unfold secAddRand
    omega
  · unfold secAddAnds
    omega
  obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s p t P hP
  obtain ⟨P₂, R₂, c₂, h₂, hR₂, m₂⟩ := split_region p q t R₁ hR₁
  obtain ⟨P₃, P₄, c₃, h₃, h₄, m₃⟩ := split_region q r t R₂ hR₂
  obtain ⟨L₄, cL₄, t₄⟩ := st P₄ O h₄
  have cV := Finset.card_union_le O L₄
  obtain ⟨U, A, W, cA, cU, t₃⟩ := sr P₃ (O ∪ L₄) h₃ (by omega)
  have cW : W.card ≤ (U ∪ W).card := Finset.card_le_card Finset.subset_union_right
  obtain ⟨L₂, cL₂, t₂⟩ := sq P₂ (O ∪ L₄ ∪ A) h₂
  obtain ⟨S, T, cS, cT, t₁⟩ := sp P₁ W h₁ (by omega)
  have cV₁ := Finset.card_union_le (O ∪ L₄) A
  have cV₂ := Finset.card_union_le (O ∪ L₄ ∪ A) L₂
  have t₃' : Transfer base q r _ (pick as A ∪ pick ws W) _ := t₃.remove (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    rcases hj with (h | h) | h
    · exact Or.inr ⟨0, (zero j (pick_mem l₀ h)).2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h))
  have f₁ := t₁.frame (pick xs (O ∪ L₄ ∪ A ∪ L₂) ∪ pick ys (O ∪ L₄ ∪ A ∪ L₂)) (hx.append hy)
    fun j hj => (Finset.mem_union.mp hj).elim
      (fun h => List.mem_append_left _ (pick_mem lx h))
      (fun h => List.mem_append_right _ (pick_mem ly h))
  have f₂ := t₂.frame (pick ws W) kw fun j hj => pick_mem lw hj
  have f₃ := t₃'.frame (pick as (O ∪ L₄)) ka fun j hj => pick_mem la hj
  have g₃ := f₃.seq t₄ (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₂ := f₂.seq g₃ (by
    intro j hj
    rw [pick_union as (O ∪ L₄) A]
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₁ := f₁.seq g₂ (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  refine ⟨O ∪ L₄ ∪ A ∪ L₂ ∪ S, O ∪ L₄ ∪ A ∪ L₂ ∪ T, ?_, ?_, (g₁.mono ?_ ?_).cast ?_⟩
  · have := Finset.card_union_le (O ∪ L₄ ∪ A ∪ L₂) S
    omega
  · have := Finset.card_union_le (O ∪ L₄ ∪ A ∪ L₂) T
    omega
  · intro j hj
    rw [pick_union xs _ S, pick_union ys _ T]
    simp only [Finset.mem_union] at hj ⊢
    grind
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · have := m₁ j h
      have := m₂ j
      have := m₃ j
      simp only [Finset.mem_union]
      grind
    · simp only [Finset.mem_union]
      grind
  · unfold secAddRand
    omega

/-! ### The conversion -/

private theorem card_probe (P : Finset WireId) (a : WireId) :
    (if P = ∅ then ∅ else {a} : Finset WireId).card ≤ P.card := by
  split
  · simp
  · rename_i h
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)

private theorem mem_probe {P : Finset WireId} {a j : WireId}
    (h : j ∈ (if P = ∅ then ∅ else {a} : Finset WireId)) : j = a := by
  split at h
  · simp at h
  · exact Finset.mem_singleton.mp h

/-- The chain of secure additions and its simulator. -/
theorem sim_addAll (s : Word.State k N) (rest acc : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Known base s rest) (hc : Known base s acc)
    (lc : acc.length = n + 1)
    (hr : base + s.nextRand + rest.length * (n + secAddRand (n + 1) k) ≤ N) :
    ∃ zs t, addAllM base z (n + 1) rest acc s = (zs, t) ∧
      Step s t (rest.length * (2 * n + secAddGates (n + 1) k))
        (rest.length * (n + secAddRand (n + 1) k)) (rest.length * secAddAnds (n + 1) k) ∧
      Known base t zs ∧ zs.length = n + 1 ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ (C : Finset (Fin (n + 1))) (D : Finset WireId),
          C.card ≤ P.card + O.card ∧ D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ rest) ∧
          Transfer base s t (rest.length * (n + secAddRand (n + 1) k)) (pick acc C ∪ D)
            (P ∪ pick zs O) := by
  induction rest generalizing s acc with
  | nil =>
    refine ⟨acc, s, rfl, by simpa using Step.refl s, hc, lc, fun P O hp _ => ?_⟩
    refine ⟨O, ∅, by simp, by simp, by simp, ?_⟩
    rw [region_empty hp]
    have h : Transfer base s s 0 (pick acc O) (pick acc O) :=
      Transfer.refl hc (by omega) fun j hj => pick_mem lc hj
    exact (h.mono (by simp) (by simp)).cast (by simp)
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_mul] at hr
    have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
    have hx' : Known base s rest := fun j hj => hx j (by simp [hj])
    obtain ⟨ys, u, eu, hu, ky, ly, su⟩ :=
      sim_reshare (base := base) (n := n) s a hz vz ha (by omega)
    obtain ⟨bs, v, ev, hv, kb, lb, sv⟩ := sim_secAdd (base := base) (n := n + 1) u acc ys
      (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x)) (hc.keep hu) ky lc ly
      (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨zs, t, et, ht, kz, lz, st⟩ := ih v bs (huv.valid hz)
      (fun x => (huv.old _ _ hz).trans (vz x)) (hx'.keep huv) kb lb (by rw [huv.rand]; omega)
    refine ⟨zs, t, (addAll_run eu ev).trans et, (huv.trans ht).cast ?_ ?_ ?_, kz, lz,
      fun P O hP hcard => ?_⟩
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s u t P hP
    obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R₁ hR₁
    obtain ⟨C, D, cC, cD, hD, t₃⟩ := st P₃ O h₃ (by omega)
    obtain ⟨X, Y, cX, cY, t₂⟩ := sv P₂ C h₂ (by omega)
    have t₁ := su P₁ Y h₁ (by omega)
    have f₁ := t₁.frame (pick acc X ∪ D) (hc.append hx') fun j hj =>
      (Finset.mem_union.mp hj).elim (fun h => List.mem_append_left _ (pick_mem lc h))
        (fun h => List.mem_append_right _ (hD j h))
    have f₂ := t₂.frame D (hx'.keep hu) hD
    have g₂ := f₂.seq t₃ (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
    have g₁ := f₁.seq g₂ (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
    refine ⟨X, D ∪ (if P₁ = ∅ then ∅ else {a}), by omega, ?_, ?_, (g₁.mono ?_ ?_).cast ?_⟩
    · have e₁ := Finset.card_union_le D (if P₁ = ∅ then ∅ else {a})
      have e₂ := card_probe P₁ a
      omega
    · intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · exact List.mem_cons_of_mem _ (hD j h)
      · exact (mem_probe h).symm ▸ List.mem_cons_self
    · intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind
    · intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · have := m₁ j h
        have := m₂ j
        simp only [Finset.mem_union]
        grind
      · simp only [Finset.mem_union]
        grind
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega

/-- The conversion and its simulator. -/
theorem sim_a2b (s : Word.State k N) (a : WireId) (rest : List WireId) (hl : rest.length = n)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0) (hx : Known base s (a :: rest))
    (hr : base + s.nextRand + cgvA2BRand (n + 1) k ≤ N) :
    ∃ zs t, cgvA2BM base z (a :: rest) s = (zs, t) ∧
      Step s t (cgvA2BGates (n + 1) k) (cgvA2BRand (n + 1) k) (n * secAddAnds (n + 1) k) ∧
      Known base t zs ∧ zs.length = n + 1 ∧
      (∀ x, total t zs x = ((a :: rest).map (valAt s x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ D : Finset WireId, D.card ≤ P.card ∧
          (∀ j ∈ D, j ∈ a :: rest) ∧
          Transfer base s t (cgvA2BRand (n + 1) k) D (P ∪ pick zs O) := by
  subst n
  unfold cgvA2BRand at hr
  rw [Nat.add_sub_cancel] at hr
  have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
  have hx' : Known base s rest := fun j hj => hx j (by simp [hj])
  obtain ⟨ys, u, eu, hu, ky, ly, su⟩ :=
    sim_reshare (base := base) (n := rest.length) s a hz vz ha (by omega)
  have hz' := hu.valid hz
  have vz' (x) : valAt u x z = 0 := (hu.old _ _ hz).trans (vz x)
  obtain ⟨zs, t, et, ht, kz, lz, st⟩ := sim_addAll (base := base) (n := rest.length) u rest ys
    hz' vz' (hx'.keep hu) ky ly (by rw [hu.rand]; omega)
  refine ⟨zs, t, ?_, (hu.trans ht).cast ?_ ?_ (Nat.zero_add _), kz, lz, fun x => ?_,
    fun P O hP hc => ?_⟩
  · rw [cgvA2BM]
    exact (bind_run eu).trans et
  · rw [cgvA2BGates, Nat.add_sub_cancel]
  · rw [cgvA2BRand, Nat.add_sub_cancel]
  · obtain ⟨ys', u', eu', _, _, _, vy, _⟩ := run_reshare (base := base) (n := rest.length) s a hz
      vz (ha a (by simp)).1 (by omega)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eu.symm.trans eu')
    obtain ⟨zs', t', et', _, _, _, vt⟩ := run_addAll (base := base) (n := rest.length) u rest ys
      hz' vz' (hx'.keep hu).valid ky.valid ly (by rw [hu.rand]; omega)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
    rw [vt, vy, hu.map hx'.valid, List.map_cons, List.sum_cons]
  obtain ⟨P₁, P₂, c₁, h₁, h₂, m₁⟩ := split_region s u t P hP
  obtain ⟨C, D, cC, cD, hD, t₂⟩ := st P₂ O h₂ (by omega)
  have t₁ := su P₁ C h₁ (by omega)
  have f₁ := t₁.frame D hx' hD
  have g₁ := f₁.seq t₂ (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  refine ⟨(if P₁ = ∅ then ∅ else {a}) ∪ D, ?_, ?_, (g₁.mono (fun _ h => h) ?_).cast ?_⟩
  · have e₁ := Finset.card_union_le (if P₁ = ∅ then ∅ else {a}) D
    have e₂ := card_probe P₁ a
    omega
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact (mem_probe h).symm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hD j h)
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · have := m₁ j h
      simp only [Finset.mem_union]
      grind
    · simp only [Finset.mem_union]
      grind
  · rw [cgvA2BRand, Nat.add_sub_cancel]

end Masking.CGV
