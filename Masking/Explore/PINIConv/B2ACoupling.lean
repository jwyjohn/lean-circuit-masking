/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2AExecution

/-!
# Matching the additive total across random tape blocks

The relation between executions can include equality of a decoded sum.
The second permutation can depend on the first block. A permutation of
the initial block translates one free coordinate to match the total.
-/

@[expose] public section

namespace Masking.PINIConv.B2A

open Word BCZ Coron CGV

variable {k N base n r l : ℕ} {s u : Word.State k N} {a b : Words N k}
  {R T : Words N k → Words N k → Prop}

/-- Match the relation on every extension of two fixed pasts. -/
def Couple (base : ℕ) (s : Word.State k N) (r : ℕ) (a b : Words N k)
    (R : Words N k → Words N k → Prop) : Prop :=
  ∃ d : Equiv.Perm (Words r k), ∀ x y, Past base s x a → Past base s y b →
    masks r base s y = d (masks r base s x) → R x y

/-- Pass to a consequence of the matched relation. -/
theorem Couple.imp (h : Couple base s r a b R) (f : ∀ x y, R x y → T x y) :
    Couple base s r a b T := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun x y hx hy hm => f x y (hd x y hx hy hm)⟩

private theorem past_block (hu : u.nextRand = s.nextRand + r)
    {x y : Words N k} (hx : Past base s x a) (hy : Past base s y a)
    (hm : masks r base s x = masks r base s y) : Past base u x y := by
  intro i hi
  by_cases h : i.val < base + s.nextRand
  · exact (hx i h).trans (hy i h).symm
  obtain ⟨j, hj⟩ : ∃ j : Fin r, i.val = base + s.nextRand + j.val :=
    ⟨⟨i.val - (base + s.nextRand), by omega⟩, by simp; omega⟩
  have e := congrFun hm j
  unfold masks at e
  rw [← hj, valAt_input _ _ _ i.isLt, valAt_input _ _ _ i.isLt] at e
  exact e

/-- Couple two consecutive blocks. Keep both relations on the complete executions. -/
theorem Couple.seq (h : Couple base s r a b R) (hu : u.nextRand = s.nextRand + r)
    (hr : base + u.nextRand + l ≤ N) (next : ∀ x y, R x y → Couple base u l x y T) :
    Couple base s (r + l) a b (fun x y => R x y ∧ T x y) := by
  classical
  obtain ⟨d, hd⟩ := h
  have second (m : Words r k) : ∃ f : Equiv.Perm (Words l k), ∀ x y,
      Past base s x a → Past base s y b → masks r base s x = m → masks r base s y = d m →
      masks l base u y = f (masks l base u x) → T x y := by
    by_cases e : ∃ x y, Past base s x a ∧ Past base s y b ∧
        masks r base s x = m ∧ masks r base s y = d m
    · obtain ⟨p, q, hp, hq, ep, eq⟩ := e
      obtain ⟨f, hf⟩ := next p q (hd p q hp hq (by rw [ep, eq]))
      exact ⟨f, fun x y hx hy ex ey => hf x y
        (past_block hu hx hp (ex.trans ep.symm))
        (past_block hu hy hq (ey.trans eq.symm))⟩
    · exact ⟨Equiv.refl _, fun x y hx hy ex ey => (e ⟨x, y, hx, hy, ex, ey⟩).elim⟩
  choose f hf using second
  let e : Words (r + l) k ≃ Words r k × Words l k := (Fin.appendEquiv r l).symm
  have split (x) : e (masks (r + l) base s x) = (masks r base s x, masks l base u x) := by
    refine Prod.ext (funext fun i => rfl) (funext fun i => ?_)
    change valAt s x (base + s.nextRand + (r + i.val)) = valAt u x (base + u.nextRand + i.val)
    have h₁ : base + s.nextRand + (r + i.val) < N := by omega
    have h₂ : base + u.nextRand + i.val < N := by omega
    rw [valAt_input s x _ h₁, valAt_input u x _ h₂]
    exact congrArg x (Fin.ext (by simp [hu, Nat.add_assoc]))
  refine ⟨e.trans ((d.prodShear f).trans e.symm), fun x y hx hy hm => ?_⟩
  have hsplit : e (masks _ base s y) = d.prodShear f (e (masks _ base s x)) := by
    rw [hm]
    exact e.apply_symm_apply _
  rw [split, split] at hsplit
  have h₁ : masks r base s y = d (masks r base s x) := congrArg Prod.fst hsplit
  exact ⟨hd x y hx hy h₁, hf _ x y hx hy rfl h₁ (congrArg Prod.snd hsplit)⟩

private theorem free_mask (S : Finset (Fin n)) (want : Prop) (hc : want → S.card < n)
    (p q : BitVec k) : ∃ d : Equiv.Perm (Words n k), ∀ ρ,
      (∀ i ∈ S, ρ i = d ρ i) ∧ (want → p + ∑ i, ρ i = q + ∑ i, d ρ i) := by
  by_cases h : want
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin n)).card by simpa using hc h)
    let δ : Words n k := fun i => if i = j then p - q else 0
    refine ⟨Equiv.addRight δ, fun ρ => ⟨fun i hi => ?_, fun _ => ?_⟩⟩
    · have hn : i ≠ j := fun e => hj (e ▸ hi)
      change ρ i = ρ i + δ i
      simp [δ, hn]
    · change p + ∑ i, ρ i = q + ∑ i, (ρ i + δ i)
      have hd : ∑ i, δ i = p - q := by
        rw [Finset.sum_eq_single j]
        · simp [δ]
        · intro i _ hne
          simp [δ, hne]
        · simp
      rw [Finset.sum_add_distrib, hd]
      abel
  · exact ⟨Equiv.refl _, fun _ => ⟨fun _ _ => rfl, fun hw => (h hw).elim⟩⟩

variable {rs ns xs : List WireId}

private theorem Masks.index (tr : Masks base n s u rs ns) (j : WireId)
    (hj : Region base s u j ∨ j ∈ rs ∨ j ∈ ns) :
    ∃ i : Fin n, ∀ x y, masks n base s x i = masks n base s y i → valAt u x j = valAt u y j := by
  rcases hj with h | h | h
  · exact tr.localWire j h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have len : rs.length = n := by simpa using congrArg List.length (tr.raw (fun _ => 0))
    have e (x) : valAt u x rs[i] = masks n base s x ⟨i, hi.trans_eq len⟩ := by
      have eq := congrArg (fun l => l[i]?) (tr.raw x)
      simpa [hi, hi.trans_eq len] using eq
    exact ⟨⟨i, hi.trans_eq len⟩, fun x y he => (e x).trans (he.trans (e y).symm)⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have len : ns.length = n := by simpa using congrArg List.length (tr.neg (fun _ => 0))
    have e (x) : valAt u x ns[i] = -masks n base s x ⟨i, hi.trans_eq len⟩ := by
      have eq := congrArg (fun l => l[i]?) (tr.neg x)
      simpa [hi, hi.trans_eq len] using eq
    exact ⟨⟨i, hi.trans_eq len⟩, fun x y he => (e x).trans ((congrArg Neg.neg he).trans (e y).symm)⟩

/-- Preserve the requested mask wires. When `want` holds, assume `J.card < n`
and translate a free mask to match the two sums. The initial Boolean
inputs may differ outside the requested set. -/
theorem couple_masks (tr : Masks base n s u rs ns) (hu : Step s u n n n)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (J : Finset WireId) (hJ : ∀ j ∈ J, Region base s u j ∨ j ∈ rs ∨ j ∈ ns)
    (want : Prop) (hc : want → J.card < n) (C : Finset (Fin (n + 1)))
    (hC : ∀ j ∈ pick xs C, valAt s a j = valAt s b j) :
    Couple base s n a b (fun x y =>
      (∀ j ∈ J, valAt u x j = valAt u y j) ∧
      (∀ j ∈ pick xs C, valAt u x j = valAt u y j) ∧
      (want → total u xs x + (rs.map (valAt u x)).sum =
        total u xs y + (rs.map (valAt u y)).sum)) := by
  choose f hf using fun j : J => tr.index j.val (hJ j.val j.property)
  let S := J.attach.image f
  have cS : S.card ≤ J.card := Finset.card_image_le.trans_eq Finset.card_attach
  obtain ⟨d, hd⟩ := free_mask S want (fun h => cS.trans_lt (hc h)) (total s xs a) (total s xs b)
  refine ⟨d, fun x y hxa hyb hm => ⟨fun j hj => ?_, fun j hj => ?_, fun hw => ?_⟩⟩
  · apply hf ⟨j, hj⟩ x y
    rw [hm]
    exact (hd _).1 _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
  · obtain ⟨hv, he⟩ := hx _ (pick_mem lx hj)
    rw [hu.old _ _ hv, hu.old _ _ hv, he _ _ hxa, he _ _ hyb, hC _ hj]
  · have eq {v w} (h : Past base s v w) : total u xs v = total s xs w := by
      rw [total_keep hu hx.valid, total_read _ _ lx, total_read _ _ lx]
      exact congrArg xorSum (funext (hx.read lx h))
    rw [eq hxa, eq hyb, tr.raw, tr.raw, List.sum_ofFn, List.sum_ofFn, hm]
    exact (hd _).2 hw

end Masking.PINIConv.B2A
