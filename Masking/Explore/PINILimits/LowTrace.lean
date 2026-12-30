/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Diagonal

/-!
# Gate bounds from the low three bits

A projection assigns a three-bit function to each gate. A local map
of the gate value must recover that function on every input and tape.
The functions use the two low input words and a surjective image of
the tape. An output must be available with its actual low bits.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv TwoBits Uses

variable {k m n : ℕ} {d : Bool} {c : A2BCircuit k}

/-- At width at least three a well-formed correct two-share 1-PINI B2A needs six gates or more
on the XOR, addition and subtraction basis with any number of random words. -/
theorem six_le_size_of_binary_b2a (hk : 3 ≤ k) (c : A2BCircuit k)
    (hb : c.countOps outsideBinary = 0) (h : IsPINIB2A c) : 6 ≤ c.size := by
  refine six_le hk (from_circuit false c h.1 hb ?_ h.2.2)
  intro x t
  have he := h.2.1 x t 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at he
  exact he

/-- At width at least three a well-formed correct two-share 1-PINI A2B
on the same basis needs at least six gates. -/
theorem six_le_size_of_binary_a2b (hk : 3 ≤ k) (c : A2BCircuit k)
    (hb : c.countOps outsideBinary = 0) (h : IsPINIA2B c) : 6 ≤ c.size :=
  six_le hk (from_circuit true c h.1 hb (A2BCircuit.out_xor_out h.2.1) h.2.2)

/-- Raw words and the views of gates with indices below l. -/
def available (F : Fin n → V 3 m) (l : ℕ) (z : V 3 m) :=
  Raw z ∨ ∃ i, i.val < l ∧ F i = z

/-- A local view of each gate with at most one projected operation per gate. -/
structure LowTrace (c : A2BCircuit k) (m : ℕ) where
  /-- Project the full tape onto m three-bit words. -/
  tape : (Fin c.randCount → BitVec k) → (Fin m → BitVec 3)
  /-- Every small tape occurs. -/
  onto : Function.Surjective tape
  /-- The gate functions on the small words. -/
  F : Fin c.size → V 3 m
  /-- A probe of the gate determines the projected value. -/
  view : ∀ i, ∃ f : BitVec k → BitVec 3, ∀ x t,
    f ((c.toGadget (wordInterp k)).wire (some (.gate i)) x t) =
      F i ((x 0 0).setWidth 3) ((x 0 1).setWidth 3) (tape t)
  /-- Each gate supplies a copy or one XOR, addition or subtraction. -/
  step : ∀ i, available F i.val (F i) ∨
    ∃ o x y, available F i.val x ∧ available F i.val y ∧ F i = val (o,x,y)
  /-- The two projected outputs are the actual low words. -/
  out : ∀ j, ∃ z, available F c.size z ∧ ∀ x t,
    ((c.toGadget (wordInterp k)).output x t 0 j).setWidth 3 =
      z ((x 0 0).setWidth 3) ((x 0 1).setWidth 3) (tape t)

namespace LowTrace

private theorem good (T : LowTrace c m) (hk : 3 ≤ k)
    (hs : IsPINI (c.toGadget (wordInterp k)) 1) (i) : Good (T.F i) := by
  obtain ⟨S,hS,h⟩ := ((isPINI_one_iff_wire _).mp hs).1 (some (.gate i))
  obtain ⟨f,hf⟩ := T.view i
  let x (u v : BitVec 3) := fun _ : Fin 1 => ![u.setWidth k,v.setWidth k]
  have eq u v t : f ((c.toGadget (wordInterp k)).wire (some (.gate i)) (x u v) t) =
      T.F i u v (T.tape t) := by
    rw [hf]
    change T.F i ((u.setWidth k).setWidth 3) ((v.setWidth k).setWidth 3) _ = _
    rw [ThreeBits.lift_low hk,ThreeBits.lift_low hk]
  by_cases h₀ : (0 : Fin 2) ∈ S
  · left
    intro u v t z
    obtain ⟨s,rfl⟩ := T.onto t
    obtain ⟨e,ee⟩ := (h (x u v) (x u z) (by
      intro _ j hj
      rw [Finset.card_le_one.mp hS _ hj _ h₀]
      rfl)).exists_equiv
    exact ⟨_,(eq u z _).symm.trans ((congrArg f (ee s)).trans (eq u v s))⟩
  · right
    intro v u t z
    obtain ⟨s,rfl⟩ := T.onto t
    obtain ⟨e,ee⟩ := (h (x u v) (x z v) (by
      intro _ j hj
      fin_cases j
      · exact (h₀ hj).elim
      · rfl)).exists_equiv
    exact ⟨_,(eq z v _).symm.trans ((congrArg f (ee s)).trans (eq u v s))⟩

private theorem run (T : LowTrace c m) (hk : 3 ≤ k)
    (hs : IsPINI (c.toGadget (wordInterp k)) 1)
    (hc : ∀ x t, join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join (!d) (x 0 0) (x 0 1))
    (P : V 3 m → Prop) (hp : ∀ z, Raw z → P z)
    (S : Finset (Fin c.size)) (hS : ∀ i ∈ S, P (T.F i)) :
    ∃ g, Can d g P ∧ g + S.card ≤ c.size := by
  let Q (l : ℕ) (z : V 3 m) := P z ∨ available T.F l z
  have base : Can d 0 (Q c.size) := by
    obtain ⟨f,hf,ef⟩ := T.out 0
    obtain ⟨g,hg,eg⟩ := T.out 1
    refine ⟨_,_,_,.done f g ?_,le_rfl,?_⟩
    · intro u v t
      obtain ⟨s,rfl⟩ := T.onto t
      have e := congrArg (BitVec.setWidth 3) (hc (fun _ => ![u.setWidth k,v.setWidth k]) s)
      rw [ThreeBits.join_low hk,ThreeBits.join_low hk,ef,eg] at e
      change join d (f ((u.setWidth k).setWidth 3) ((v.setWidth k).setWidth 3) _)
        (g ((u.setWidth k).setWidth 3) ((v.setWidth k).setWidth 3) _) =
        join (!d) ((u.setWidth k).setWidth 3) ((v.setWidth k).setWidth 3) at e
      rwa [ThreeBits.lift_low hk,ThreeBits.lift_low hk] at e
    · simp only [Multiset.forall_mem_cons]
      exact ⟨.inr hf,.inr hg,by simp⟩
  have rec' : ∀ l ≤ c.size, ∀ j, Can d j (Q l) →
      ∃ g, Can d g P ∧ g + (S.filter (fun i => i.val < l)).card ≤ j+l := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      refine ⟨j,hj.mono le_rfl ?_,by simp⟩
      rintro z (h | h | ⟨i,hi,_⟩)
      · exact h
      · exact hp _ h
      · omega
    | succ l ih =>
      intro hl j hj
      let i : Fin c.size := ⟨l,hl⟩
      have sub : ∀ z, Q (l+1) z → Q l z ∨ z = T.F i := by
        rintro z (h | h | ⟨q,hq,rfl⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        by_cases ht : q.val < l
        · exact .inl (.inr (.inr ⟨q,ht,rfl⟩))
        exact .inr (congrArg T.F (Fin.ext (show q.val = l by omega)))
      by_cases hi : i ∈ S
      · have he : S.filter (fun q => q.val < l+1) =
            insert i (S.filter (fun q => q.val < l)) := by
          ext q
          simp only [Finset.mem_filter,Finset.mem_insert,Fin.ext_iff,i]
          have heq : q.val = l → q ∈ S := fun h => (show i = q from Fin.ext h.symm) ▸ hi
          constructor
          · rintro ⟨ha,hb⟩
            exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb)).symm.imp_right (fun h => ⟨ha,h⟩)
          · rintro (h | ⟨ha,hb⟩)
            · exact ⟨heq h,by omega⟩
            · exact ⟨ha,by omega⟩
        rw [he, Finset.card_insert_of_notMem (by simp [i])]
        obtain ⟨g,hg,hg'⟩ := ih (by omega) j (hj.mono le_rfl (fun z hz =>
          (sub z hz).elim id fun e => .inl (e.symm ▸ hS i hi)))
        exact ⟨g,hg,by omega⟩
      · have he : S.filter (fun q => q.val < l+1) = S.filter (fun q => q.val < l) := by
          ext q
          simp only [Finset.mem_filter]
          have hq : q ∈ S → q.val ≠ l := fun h e => hi ((show q = i from Fin.ext e) ▸ h)
          exact ⟨fun h => ⟨h.1,lt_of_le_of_ne (Nat.le_of_lt_succ h.2) (hq h.1)⟩,
            fun h => ⟨h.1,by omega⟩⟩
        rw [he,show j+(l+1) = j+1+l by omega]
        apply ih (by omega)
        rcases T.step i with h | ⟨o,x,y,hx,hy,e⟩
        · exact hj.mono (by omega) fun z hz => (sub z hz).elim id fun he => .inr (he.symm ▸ h)
        have good := T.good hk hs i
        rw [e] at good
        exact Can.gate o (P := Q l) (.inr hx) (.inr hy) good
          (hj.mono le_rfl fun z hz => (sub z hz).imp_right (·.trans e))
  have hfilter : S.filter (fun i => i.val < c.size) = S := by
    ext i
    simp
  simpa only [hfilter,zero_add] using rec' _ le_rfl 0 base

end LowTrace

/-- Both XOR masks occur at distinct gates in a projection to one word. -/
def LowMasks (c : A2BCircuit k) :=
  ∃ T : LowTrace c 1, ∃ i j, i ≠ j ∧ T.F i = val (0,a,r 0) ∧ T.F j = val (0,b,r 0)

private theorem b2a_join (h : IsPINIB2A c) (x t) :
    join false ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join true (x 0 0) (x 0 1) := by
  have he := h.2.1 x t 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at he
  exact he

/-- At width at least three a well-formed correct two-share 1-PINI B2A
with a low trace needs at least six gates. The trace, correctness and
security hypotheses are part of the statement. -/
theorem six_le_size_of_low_b2a (hk : 3 ≤ k) (T : LowTrace c m)
    (h : IsPINIB2A c) : 6 ≤ c.size := by
  obtain ⟨g,hg,le⟩ := T.run hk h.2.2 (d := false) (b2a_join h) Raw
    (fun _ h => h) ∅ (by simp)
  exact (six_le le_rfl hg).trans (by omega)

/-- At width at least three a well-formed correct two-share 1-PINI A2B
with a low trace needs at least six gates. The trace, correctness and
security hypotheses are part of the statement. -/
theorem six_le_size_of_low_a2b (hk : 3 ≤ k) (T : LowTrace c m)
    (h : IsPINIA2B c) : 6 ≤ c.size := by
  obtain ⟨g,hg,le⟩ := T.run hk h.2.2 (d := true) (A2BCircuit.out_xor_out h.2.1)
    Raw (fun _ h => h) ∅ (by simp)
  exact (six_le le_rfl hg).trans (by omega)

private theorem seven (hk : 3 ≤ k) (h : LowMasks c)
    (hs : IsPINI (c.toGadget (wordInterp k)) 1)
    (hc : ∀ x t, join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join (!d) (x 0 0) (x 0 1)) :
    7 ≤ c.size := by
  obtain ⟨T,i,j,hij,hi,hj⟩ := h
  obtain ⟨g,hg,le⟩ := T.run hk hs hc Masked (fun _ h => .inl h) {i,j} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro l (rfl | rfl)
    · exact .inr (.inl hi)
    · exact .inr (.inr hj))
  simp [hij] at le
  have := five_of_masks hg
  omega

/-- At width at least three a well-formed correct two-share 1-PINI B2A
with projected masks needs at least seven gates. -/
theorem seven_le_size_of_lowMasks_b2a (hk : 3 ≤ k) (hm : LowMasks c)
    (h : IsPINIB2A c) : 7 ≤ c.size :=
  seven (d := false) hk hm h.2.2 (b2a_join h)

/-- At width at least three a well-formed correct two-share 1-PINI A2B
with projected masks needs at least seven gates. -/
theorem seven_le_size_of_lowMasks_a2b (hk : 3 ≤ k) (hm : LowMasks c)
    (h : IsPINIA2B c) : 7 ≤ c.size :=
  seven (d := true) hk hm h.2.2 (A2BCircuit.out_xor_out h.2.1)

/-- A well-formed correct two-share 1-PINI conversion with a low trace,
width at least three and size at most g gives a support program with
budget g at width three on g / 2 tape coordinates. The trace, correctness
and security hypotheses are part of the statement. -/
theorem LowTrace.bounded {g : ℕ} (T : LowTrace c m) (hk : 3 ≤ k)
    (hg : c.size ≤ g) (h : if d then IsPINIA2B c else IsPINIB2A c) :
    Can d g (Raw (k := 3) (m := g/2)) := by
  have e : ∃ j, Can d j (Raw (k := 3) (m := m)) ∧ j + (∅ : Finset (Fin c.size)).card ≤ c.size := by
    cases d
    · change IsPINIB2A c at h
      exact T.run hk h.2.2 (b2a_join h) Raw (fun _ hh => hh) ∅ (by simp)
    · change IsPINIA2B c at h
      exact T.run (d := true) hk h.2.2 (A2BCircuit.out_xor_out h.2.1) Raw (fun _ hh => hh)
        ∅ (by simp)
  obtain ⟨j,hj,hle⟩ := e
  exact Can.compact (by decide) (hj.mono (by omega) (fun _ hh => hh))

end Masking.PINILimits
