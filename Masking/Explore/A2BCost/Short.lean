/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Model
public import Masking.Circuit.Execution

/-!
# A shorter first round of Goubin's A2B

Let `b` be the value before the last two gates of the initialization.
The first round computes `(t AND r) XOR (b XOR (t AND A)) XOR (t AND A)` before the shift.
The circuit below uses `(t AND r) XOR b`. It still computes the original loop parameter
`ω = b XOR (t AND A)` for later rounds. Every retained wire agrees pointwise with a wire of
`goubinA2B`. This transfers the security proof for a single probe.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open Word (valAt)

/-- Goubin's program with the cancellation in the first carry round. -/
def shortA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.shl γ 1
  let x ← Word.xor γ r
  let u ← Word.and γ x
  let x ← Word.xor t a
  let g ← Word.xor γ x
  let g ← Word.and g r
  let b ← Word.xor u g
  let g ← Word.and t a
  let ω ← Word.xor b g
  let g ← Word.and t r
  let g ← Word.xor g b
  let t ← Word.shl g 1
  let t ← goubinA2BLoopM a r ω (k - 2) t
  let x ← Word.xor x t
  pure [[x, r]]

/-- The shorter circuit uses one random word and retains the second input share. -/
def shortA2B (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (shortA2BBody k)

namespace A2BCost

variable {k : ℕ}

private abbrev St (k : ℕ) := Word.State k 3

-- The prefix ends at wire 9, the value b.
private def base (k : ℕ) : St k :=
  let s := (freshRand 2 (BuildState.empty (wordSignature k) 3)).2
  let s := (Word.shl 2 1 s).2
  let s := (Word.xor 2 1 s).2
  let s := (Word.and 2 4 s).2
  let s := (Word.xor 3 0 s).2
  let s := (Word.xor 2 6 s).2
  let s := (Word.and 7 1 s).2
  (Word.xor 5 8 s).2

private def common (s : St k) : St k :=
  let s := (Word.and 3 0 s).2
  let s := (Word.xor 9 10 s).2
  (Word.and 3 1 s).2

private def leftStart (s : St k) : St k := (Word.xor 12 9 (common s)).2

private def rightStart (s : St k) : St k :=
  let s := (Word.xor 12 11 (common s)).2
  let s := (Word.and 3 0 s).2
  (Word.xor 13 14 s).2

private def originalId (i : ℕ) := if i < 13 then i else i + 2

private structure Tracks (s t : St k) : Prop where
  start : 11 ≤ s.size
  size : t.size = s.size + 2
  ok : s.ok = true
  rand : s.nextRand = 1
  same : ∀ x i, i < 3 + s.size → valAt s x i = valAt t x (originalId i)

private theorem tracks_start (s : St k) (hs : s.size = 7) (ok : s.ok = true)
    (rand : s.nextRand = 1) : Tracks (leftStart s) (rightStart s) := by
  obtain ⟨a, ea, ha, va⟩ := Word.run_and s (a := 3) (b := 0) (by rw [hs]; decide) (by rw [hs]; decide)
  have sa : a.size = 8 := by rw [ha.size, hs]
  obtain ⟨b, eb, hb, vb⟩ := Word.run_xor a (a := 9) (b := 10) (by rw [sa]; decide) (by rw [sa]; decide)
  have sb : b.size = 9 := by rw [hb.size, sa]
  obtain ⟨c, ec, hc, _⟩ := Word.run_and b (a := 3) (b := 1) (by rw [sb]; decide) (by rw [sb]; decide)
  have sc : c.size = 10 := by rw [hc.size, sb]
  obtain ⟨u, eu, hu, vu⟩ := Word.run_xor c (a := 12) (b := 9) (by rw [sc]; decide) (by rw [sc]; decide)
  obtain ⟨v, ev, hv, vv⟩ := Word.run_xor c (a := 12) (b := 11) (by rw [sc]; decide) (by rw [sc]; decide)
  have sv : v.size = 11 := by rw [hv.size, sc]
  obtain ⟨w, ew, hw, vw⟩ := Word.run_and v (a := 3) (b := 0) (by rw [sv]; decide) (by rw [sv]; decide)
  have sw : w.size = 12 := by rw [hw.size, sv]
  obtain ⟨z, ez, hz, vz⟩ := Word.run_xor w (a := 13) (b := 14) (by rw [sw]; decide) (by rw [sw]; decide)
  simp only [leftStart, rightStart, common, ea, eb, ec, eu, ev, ew, ez]
  refine ⟨by rw [hu.size, sc], by rw [hz.size, sw, hu.size, sc],
    by rw [hu.ok, hc.ok, hb.ok, ha.ok, ok], by rw [hu.rand, hc.rand, hb.rand, ha.rand, rand], ?_⟩
  intro x i hi
  rw [hu.size, sc] at hi
  by_cases h : i < 13
  · rw [originalId, ite_eq_left h]
    have hp : i < 3 + c.size := by omega
    exact (hu.old x i hp).trans (((hv.trans hw).trans hz).old x i hp).symm
  · rw [show i = 13 by omega]
    change valAt u x 13 = valAt z x 15
    simp only [sc, sw, sv, sa, hs, Nat.reduceAdd] at vu vz vw vv vb va
    have hcv := ((ha.trans hb).trans hc).trans hv
    rw [vu, vz, hw.old _ 13 (by omega), vv, vw, hcv.old _ 3 (by omega),
      hcv.old _ 0 (by omega), hc.old _ 11 (by omega), vb, va,
      (hb.trans hc).old _ 9 (by omega)]
    simp [BitVec.xor_assoc]

variable {s t : Word.State k 3}

private theorem Tracks.valid (h : Tracks s t) {i : ℕ} (hi : i < 3 + s.size) :
    originalId i < 3 + t.size := by
  rw [h.size, originalId]
  split <;> omega

private theorem Tracks.emit (h : Tracks s t) (op : WordOp k) (args : List WireId)
    (len : args.length = (wordSignature k).Arity op) (ha : Word.Valid s args) :
    ∃ u v, emitL op args s = (3 + s.size, u) ∧
      emitL op (args.map originalId) t = (originalId (3 + s.size), v) ∧
      Tracks u v ∧ u.size = s.size + 1 := by
  obtain ⟨u, eu, hu, vu⟩ := Word.run_emitL s op args len ha
  obtain ⟨v, ev, hv, vv⟩ := Word.run_emitL t op (args.map originalId)
    (by rw [List.length_map, len]) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact h.valid (ha i hi))
  have hs := h.start
  have en : originalId (3 + s.size) = 3 + t.size := by
    rw [originalId, ite_eq_right (by omega), h.size, Nat.add_assoc]
  refine ⟨u, v, eu, by rw [en, ev], ⟨by rw [hu.size]; omega, by rw [hv.size, hu.size, h.size],
    hu.ok.trans h.ok, hu.rand.trans h.rand, ?_⟩, hu.size⟩
  intro x i hi
  rw [hu.size] at hi
  by_cases e : i < 3 + s.size
  · rw [hu.old _ _ e, hv.old _ _ (h.valid e), h.same _ _ e]
  rw [show i = 3 + s.size by omega, en, vu, vv]
  congr 1
  funext j
  have hj : j.val < args.length := len.symm ▸ j.isLt
  rw [← List.getElem_eq_getD (h := hj),
    ← List.getElem_eq_getD (h := show j.val < (args.map originalId).length by simpa),
    List.getElem_map, h.same _ _ (ha.get _ hj)]

private theorem Tracks.loop (n : ℕ) (h : Tracks s t) (i : ℕ) (hi : i < 3 + s.size) :
    ∃ (j : ℕ) (u v : St k), goubinA2BLoopM 0 1 11 n i s = (j, u) ∧
      goubinA2BLoopM 0 1 11 n (originalId i) t = (originalId j, v) ∧
      Tracks u v ∧ j < 3 + u.size := by
  induction n generalizing s t i with
  | zero => exact ⟨i, s, t, rfl, rfl, h, hi⟩
  | succ n ih =>
    have hs := h.start
    obtain ⟨s₁, t₁, e₁, f₁, h₁, a₁⟩ := h.emit .and [i, 1] rfl (by simp [Word.Valid, WireId]; omega)
    obtain ⟨s₂, t₂, e₂, f₂, h₂, a₂⟩ := h₁.emit .xor [3 + s.size, 11] rfl
      (by simp [Word.Valid, WireId]; omega)
    obtain ⟨s₃, t₃, e₃, f₃, h₃, a₃⟩ := h₂.emit .and [i, 0] rfl (by simp [Word.Valid, WireId]; omega)
    obtain ⟨s₄, t₄, e₄, f₄, h₄, a₄⟩ := h₃.emit .xor [3 + s₁.size, 3 + s₂.size] rfl
      (by simp [Word.Valid, WireId]; omega)
    obtain ⟨s₅, t₅, e₅, f₅, h₅, a₅⟩ := h₄.emit (.shl 1) [3 + s₃.size] rfl
      (by simp [Word.Valid, WireId]; omega)
    obtain ⟨j, u, v, e, f, hu, hj⟩ := ih h₅ (3 + s₄.size) (by omega)
    refine ⟨j, u, v, ?_, ?_, hu, hj⟩
    · simp only [goubinA2BLoopM, Word.and, Word.xor, Word.shl, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e]
    · simp only [List.map_cons, List.map_nil, show originalId 0 = 0 from rfl,
        show originalId 1 = 1 from rfl, show originalId 11 = 11 from rfl] at f₁ f₂ f₃ f₄ f₅
      simp only [goubinA2BLoopM, Word.and, Word.xor, Word.shl, BuildM.bind_apply, f₁, f₂, f₃, f₄, f₅, f]

private def finish (k i n : ℕ) : BuildM (wordSignature k) 3 (List (List WireId)) := do
  let a ← Word.shl i 1
  let b ← goubinA2BLoopM 0 1 11 n a
  let j ← Word.xor 6 b
  pure [[j, 1]]

private theorem split_prefix (k : ℕ)
    (cont : WireId → WireId → WireId → WireId → WireId →
      BuildM (wordSignature k) 3 (List (List WireId))) :
    ((do
      let γ ← freshRand 2
      let t ← Word.shl γ 1
      let x ← Word.xor γ 1
      let u ← Word.and γ x
      let x ← Word.xor t 0
      let g ← Word.xor γ x
      let g ← Word.and g 1
      let b ← Word.xor u g
      let g ← Word.and t 0
      let ω ← Word.xor b g
      let g ← Word.and t 1
      cont t x b ω g) : BuildM (wordSignature k) 3 _).run' =
        cont 3 6 9 11 12 (common (base k)) := by
  let s₀ := BuildState.empty (wordSignature k) 3
  let s₁ := (freshRand 2 s₀).2
  let s₂ := (Word.shl 2 1 s₁).2
  let s₃ := (Word.xor 2 1 s₂).2
  let s₄ := (Word.and 2 4 s₃).2
  let s₅ := (Word.xor 3 0 s₄).2
  let s₆ := (Word.xor 2 6 s₅).2
  let s₇ := (Word.and 7 1 s₆).2
  let s₈ := base k
  let s₉ := (Word.and 3 0 s₈).2
  let s₁₀ := (Word.xor 9 10 s₉).2
  have h₁ : freshRand 2 (BuildState.empty (wordSignature k) 3) = (2, s₁) := rfl
  have h₂ : Word.shl 2 1 s₁ = (3, s₂) := rfl
  have h₃ : Word.xor 2 1 s₂ = (4, s₃) := rfl
  have h₄ : Word.and 2 4 s₃ = (5, s₄) := rfl
  have h₅ : Word.xor 3 0 s₄ = (6, s₅) := rfl
  have h₆ : Word.xor 2 6 s₅ = (7, s₆) := rfl
  have h₇ : Word.and 7 1 s₆ = (8, s₇) := rfl
  have h₈ : Word.xor 5 8 s₇ = (9, s₈) := rfl
  have h₉ : Word.and 3 0 s₈ = (10, s₉) := rfl
  have h₁₀ : Word.xor 9 10 s₉ = (11, s₁₀) := rfl
  have h₁₁ : Word.and 3 1 s₁₀ = (12, common (base k)) := rfl
  simp only [BuildM.run', BuildM.bind_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]

private theorem short_split (k : ℕ) :
    (shortA2BBody k).run' = finish k 13 (k - 2) (leftStart (base k)) := by
  refine (split_prefix k (fun _ x b ω g => do
    let g ← Word.xor g b
    let t ← Word.shl g 1
    let t ← goubinA2BLoopM 0 1 ω (k - 2) t
    let x ← Word.xor x t
    pure [[x, 1]])).trans ?_
  have e : Word.xor 12 9 (common (base k)) = (13, leftStart (base k)) := rfl
  rw [BuildM.bind_apply, e]
  rfl

private theorem long_split (hk : 3 ≤ k) :
    (goubinA2BBody k).run' = finish k 15 (k - 2) (rightStart (base k)) := by
  unfold goubinA2BBody
  rw [show k - 1 = k - 2 + 1 by omega]
  simp only [goubinA2BLoopM, bind_assoc]
  refine (split_prefix k (fun t x _ ω g => do
    let g ← Word.xor g ω
    let u ← Word.and t 0
    let g ← Word.xor g u
    let t ← Word.shl g 1
    let t ← goubinA2BLoopM 0 1 ω (k - 2) t
    let x ← Word.xor x t
    pure [[x, 1]])).trans ?_
  have hc : (common (base k)).size = 10 := rfl
  obtain ⟨s, e, hs, _⟩ := Word.run_xor (common (base k)) (a := 12) (b := 11)
    (by rw [hc]; decide) (by rw [hc]; decide)
  have ss : s.size = 11 := by rw [hs.size, hc]
  obtain ⟨u, f, hu, _⟩ := Word.run_and s (a := 3) (b := 0) (by rw [ss]; decide) (by rw [ss]; decide)
  have su : u.size = 12 := by rw [hu.size, ss]
  obtain ⟨v, g, _, _⟩ := Word.run_xor u (a := 13) (b := 14) (by rw [su]; decide) (by rw [su]; decide)
  simp only [BuildM.bind_apply, rightStart, e, f, g, finish, hc, ss, su, Nat.reduceAdd]

private theorem tracks_finish (n : ℕ) (h : Tracks s t) :
    ∃ (i : ℕ) (u v : St k), finish k 13 n s = ([[i, 1]], u) ∧ finish k 15 n t = ([[originalId i, 1]], v) ∧
      Tracks u v ∧ i < 3 + u.size := by
  have hs := h.start
  obtain ⟨a, b, ea, eb, hab, sa⟩ := h.emit (.shl 1) [13] rfl (by simp [Word.Valid, WireId]; omega)
  obtain ⟨j, c, d, ec, ed, hcd, hj⟩ := hab.loop n (3 + s.size) (by omega)
  have hc := hcd.start
  obtain ⟨u, v, eu, ev, huv, su⟩ := hcd.emit .xor [6, j] rfl (by simp [Word.Valid, WireId]; omega)
  change Word.shl 15 1 t = _ at eb
  change Word.xor 6 (originalId j) d = _ at ev
  change Word.shl 13 1 s = _ at ea
  change Word.xor 6 j c = _ at eu
  refine ⟨3 + c.size, u, v, ?_, ?_, huv, by omega⟩
  · simp only [finish, BuildM.bind_apply, ea, ec, eu, BuildM.pure_apply]
  · simp only [finish, BuildM.bind_apply, eb, ed, ev, BuildM.pure_apply]

private theorem tracks_body (hk : 3 ≤ k) :
    ∃ (i : ℕ) (u v : St k), (shortA2BBody k).run' = ([[i, 1]], u) ∧
      (goubinA2BBody k).run' = ([[originalId i, 1]], v) ∧ Tracks u v ∧ i < 3 + u.size := by
  rw [short_split, long_split hk]
  exact tracks_finish _ (tracks_start (base k) rfl rfl rfl)

private theorem transfer (p q : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)))
    (h : Tracks p.run'.2 q.run'.2)
    (hq : IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 q).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  have matchWire (w : Option (Wire 3 p.run'.2.size)) :
      ∃ w' : Option (Wire 3 q.run'.2.size),
        ((MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp k)).wire w =
        ((MaskedCircuit.build 1 2 2 1 1 q).toGadget (wordInterp k)).wire w' := by
    cases w with
    | none => exact ⟨none, rfl⟩
    | some w =>
      have hw := (resolve_isSome_iff _ _ (Wire.toId w)).mp (by rw [resolve_toId]; rfl)
      refine ⟨resolve _ _ (originalId (Wire.toId w)), ?_⟩
      funext x ρ
      rw [← resolve_toId w]
      exact (Word.wire_val (o := 2) p x ρ _).trans
        ((h.same _ _ hw).trans (Word.wire_val (o := 2) q x ρ _).symm)
  apply isProbingSecure_one_of_wire
  intro w a b
  obtain ⟨w', hw⟩ := matchWire w
  rw [hw]
  exact (hq {w'} (Finset.card_singleton _).le a b).comp (fun f => f ⟨w', Finset.mem_singleton_self _⟩)

end A2BCost

open A2BCost

/-- The shortened program passes the builder checks. -/
theorem shortA2B_buildOk {k : ℕ} (hk : 3 ≤ k) :
    MaskedCircuit.buildOk 1 2 2 1 1 (shortA2BBody k) = true := by
  obtain ⟨i, u, v, e, _, h, hi⟩ := tracks_body hk
  refine Word.buildOk_single (m := 1) (n := 2) (r := 1) e h.ok h.rand ?_ rfl
  simp [Word.Valid, WireId, hi]
  omega

/-- The first round saves two gates at every width of at least three bits. -/
theorem shortA2B_size {k : ℕ} (hk : 3 ≤ k) : (shortA2B k).size = 5 * k + 3 := by
  obtain ⟨i, u, v, e, f, h, _⟩ := tracks_body hk
  have hs := goubinA2B_size k (by omega)
  change (goubinA2BBody k).run'.2.size = _ at hs
  change (shortA2BBody k).run'.2.size = _
  rw [e]
  rw [f] at hs
  change v.size = _ at hs
  change u.size = _
  have := h.size
  omega

/-- Both output shares have the same values as in Goubin's circuit. -/
theorem shortA2B_output {k : ℕ} (hk : 3 ≤ k) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    ((shortA2B k).toGadget (wordInterp k)).output x ρ 0 =
      ((goubinA2B k).toGadget (wordInterp k)).output x ρ 0 := by
  obtain ⟨i, u, v, e, f, h, hi⟩ := tracks_body hk
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans
    (Eq.trans ?_ (Word.output_list (o := 2) f rfl x ρ 0).symm)
  simp only [List.map_cons, List.map_nil, h.same _ _ hi,
    h.same _ 1 (by omega), show originalId 1 = 1 from rfl]

/-- Each probe has a matching probe in Goubin's first-order secure circuit. -/
theorem isSecureA2B_shortA2B {k : ℕ} (hk : 3 ≤ k) : IsSecureA2B (shortA2B k) := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (shortA2B_buildOk hk), ?_,
    transfer (shortA2BBody k) (goubinA2BBody k) ?_ (goubinA2B_isProbingSecure k)⟩
  · intro x ρ i
    change Fin 1 → BitVec k at ρ
    rw [Subsingleton.elim i 0, shortA2B_output hk x ρ]
    exact goubinA2B_implements k x ρ 0
  · obtain ⟨_, _, _, e, f, h, _⟩ := tracks_body hk
    rw [e, f]
    exact h

/-- Upper bound from the shortened first round. -/
theorem a2bGateComplexity_le_short {k : ℕ} (hk : 3 ≤ k) :
    a2bGateComplexity k ≤ 5 * k + 3 :=
  (a2bGateComplexity_le_iff k _).mpr ⟨_, isSecureA2B_shortA2B hk, (shortA2B_size hk).le⟩

end Masking
