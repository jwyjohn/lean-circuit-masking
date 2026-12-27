/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.RandomFreeB2AAlt.Completeness

/-!
# Minimum gate counts at width two

This module uses kernel reduction for the two finite certificates. A prefix stores
the distinct tables computed so far. The final test uses a necessary condition
for a valid pair with at most one gate left. A negative answer excludes all pairs.
-/

namespace MaskingTest.RandomFreeB2AAlt.Minimum

open Masking Masking.RandomFreeB2AAlt Masking.RandomFreeB2AAlt.Two

private abbrev WordFn := WireFn 2 (BitVec 2)

-- Nibble s lists the values on the four sharings of s, in order of the first input.
private def code (f : BitFn 2) : Nat :=
  (BitVec.ofBoolListLE ((List.range 16).map fun i =>
    let a := BitVec.ofNat 2 i
    f a (a ^^^ BitVec.ofNat 2 (i / 4)))).toNat

private theorem code_test (f : BitFn 2) (i : Nat) :
    (code f).testBit i = (decide (i < 16) &&
      f (BitVec.ofNat 2 i) (BitVec.ofNat 2 i ^^^ BitVec.ofNat 2 (i / 4))) := by
  rw [code, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < 16
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [h]

private theorem code_at (f : BitFn 2) (s a : BitVec 2) :
    (code f).testBit (4*s.toNat + a.toNat) = f a (a ^^^ s) := by
  have facts : ∀ s a : BitVec 2, 4*s.toNat + a.toNat < 16 ∧
      BitVec.ofNat 2 (4*s.toNat + a.toNat) = a ∧
      BitVec.ofNat 2 ((4*s.toNat + a.toNat) / 4) = s := by decide
  obtain ⟨hi, ha, hs⟩ := facts s a
  simp only [code_test, hi, decide_true, Bool.true_and, ha, hs]

private theorem code_injective : Function.Injective code := by
  intro f g he
  funext a b
  have h := code_at f (a ^^^ b) a
  rw [he, code_at] at h
  simpa [← BitVec.xor_assoc] using h.symm

private theorem code_xor (f g : BitFn 2) :
    code (fun a b => f a b ^^ g a b) = code f ^^^ code g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16 <;> simp [code_test, hi]

private theorem code_and (f g : BitFn 2) :
    code (fun a b => f a b && g a b) = code f &&& code g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16 <;> simp [code_test, hi]

private theorem code_or (f g : BitFn 2) :
    code (fun a b => f a b || g a b) = code f ||| code g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16 <;> simp [code_test, hi]

private theorem code_not (f : BitFn 2) : code (fun a b => !f a b) = code f ^^^ 0xffff := by
  simpa only [Bool.xor_true, show code (fun _ _ => true) = 0xffff by decide] using
    code_xor f (fun _ _ => true)

-- Four bits per entry give the population counts of the sixteen nibbles.
private def weight (x : Nat) : Nat := (0x4332322132212110 >>> (4*x)) &&& 15

private def row (x s : Nat) : Nat := weight ((x >>> (4*s)) % 16)

private def secure (x : Nat) : Bool :=
  row x 0 == row x 1 && row x 0 == row x 2 && row x 0 == row x 3

private theorem row_eq (f : BitFn 2) (s : BitVec 2) :
    row (code f) s.toNat = count (fun a => f a (a ^^^ s)) true := by
  have lookup : ∀ t : BitVec 4,
      weight t.toNat = count (fun a : BitVec 2 => t.getLsbD a.toNat) true := by decide
  let t := BitVec.ofNat 4 (code f >>> (4*s.toNat))
  change weight t.toNat = _
  rw [lookup]
  have eq : (fun a : BitVec 2 => t.getLsbD a.toNat) = fun a => f a (a ^^^ s) := by
    funext a
    have ha : a.toNat < 4 := a.isLt
    simp only [t, ← BitVec.testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
      ha, decide_true, Bool.true_and, Nat.testBit_shiftRight, code_at]
  rw [eq]

private theorem secure_code {f : BitFn 2} (h : Independent f) : secure (code f) = true := by
  have eq (s : BitVec 2) : row (code f) (0#2).toNat = row (code f) s.toNat := by
    rw [row_eq, row_eq]
    exact (sameDist_iff_count_eq _ _).mp (h 0 s) true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (eq 1), beq_iff_eq.mpr (eq 2)⟩, beq_iff_eq.mpr (eq 3)⟩

private def ops (basic : Bool) (x y : Nat) : List Nat :=
  let neg := fun a : Nat => a ^^^ 0xffff
  if basic then [x ^^^ y, x &&& y] else
    [x ^^^ y, neg (x ^^^ y), x &&& y, neg (x &&& y), x ||| y, neg (x ||| y),
     x &&& neg y, neg (x &&& neg y), neg x &&& y, neg (neg x &&& y)]

private def choices (basic : Bool) : List Nat → List Nat
  | [] => []
  | x::xs => (x ^^^ 0xffff) :: xs.flatMap (ops basic x) ++ choices basic xs

private def candidates (basic : Bool) (ws : List Nat) := 0 :: 0xffff :: choices basic ws

variable {basic : Bool} {ws : List Nat} {u v z : Nat}

private theorem neg_choice (hu : u ∈ ws) : u ^^^ 0xffff ∈ choices basic ws := by
  induction ws with
  | nil => simp at hu
  | cons x xs ih =>
    rw [choices]
    rcases List.mem_cons.mp hu with rfl | h
    · simp
    · simp [ih h]

private theorem ops_swap (h : z ∈ ops basic u v) : z ∈ ops basic v u := by
  cases basic <;> simp only [ops, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at h ⊢
  · rw [Nat.xor_comm v u, Nat.and_comm v u, Nat.or_comm v u,
      Nat.and_comm v (u ^^^ 0xffff), Nat.and_comm (v ^^^ 0xffff) u]
    tauto
  · rw [Nat.xor_comm v u, Nat.and_comm v u]
    exact h

private theorem pair_choice (hu : u ∈ ws) (hv : v ∈ ws) (hne : u ≠ v)
    (h : z ∈ ops basic u v) : z ∈ choices basic ws := by
  induction ws with
  | nil => simp at hu
  | cons x xs ih =>
    rw [choices, List.mem_append]
    rcases List.mem_cons.mp hu with rfl | ha
    · exact .inl (.tail _ (List.mem_flatMap.mpr ⟨v, (List.mem_cons.mp hv).resolve_left hne.symm, h⟩))
    rcases List.mem_cons.mp hv with rfl | hb
    · exact .inl (.tail _ (List.mem_flatMap.mpr ⟨u, ha, ops_swap h⟩))
    exact .inr (ih ha hb)

private theorem unary_choice (op : Bool → Bool) {f : BitFn 2} (hf : code f ∈ ws) :
    code (fun a b => op (f a b)) ∈ ws ∨
      code (fun a b => op (f a b)) ∈ candidates basic ws := by
  have all : ∀ t : Bool → Bool, t = id ∨ t = (!·) ∨ t = (fun _ => false) ∨
      t = (fun _ => true) := by decide
  rcases all op with rfl | rfl | rfl | rfl
  · exact .inl hf
  · exact .inr (.tail _ (.tail _ (code_not f ▸ neg_choice hf)))
  · right
    change code (fun _ _ => false) ∈ _
    rw [show code (fun _ _ => false) = 0 by decide]
    exact .head _
  · right
    change code (fun _ _ => true) ∈ _
    rw [show code (fun _ _ => true) = 0xffff by decide]
    exact .tail _ (.head _)

private theorem gate_choice {op : Bool → Bool → Bool} {f g : BitFn 2} (ho : Allowed basic op)
    (hf : code f ∈ ws) (hg : code g ∈ ws) :
    code (gate op f g) ∈ ws ∨ code (gate op f g) ∈ candidates basic ws := by
  by_cases he : code f = code g
  · obtain rfl := code_injective he
    exact unary_choice (fun t => op t t) hf
  have full : ∀ t : Bool → Bool → Bool,
      t = (fun x _ => x) ∨ t = (fun _ y => y) ∨ t = (fun x _ => !x) ∨
      t = (fun _ y => !y) ∨ t = (fun _ _ => false) ∨ t = (fun _ _ => true) ∨
      t = xor ∨ t = (fun x y => !(x ^^ y)) ∨ t = and ∨ t = (fun x y => !(x && y)) ∨
      t = or ∨ t = (fun x y => !(x || y)) ∨ t = (fun x y => x && !y) ∨
      t = (fun x y => !(x && !y)) ∨ t = (fun x y => !x && y) ∨
      t = (fun x y => !(!x && y)) := by
    intro t
    simp only [funext_iff, Bool.forall_bool]
    cases t false false <;> cases t false true <;> cases t true false <;>
      cases t true true <;> decide
  have binary (p : code (gate op f g) ∈ ops basic (code f) (code g)) :
      code (gate op f g) ∈ candidates basic ws := .tail _ (.tail _ (pair_choice hf hg he p))
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases full op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact .inl hf
    · exact .inl hg
    · exact unary_choice (!·) hf
    · exact unary_choice (!·) hg
    · exact unary_choice (fun _ => false) hf
    · exact unary_choice (fun _ => true) hf
    all_goals
      right
      apply binary
      unfold gate
      simp only [code_not, code_xor, code_and, code_or, ops, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, true_or, or_true]
  · right
    apply binary
    unfold gate
    rw [code_xor]
    cases basic <;> simp [ops]
  · right
    apply binary
    unfold gate
    rw [code_and]
    cases basic <;> simp [ops]
  · exact unary_choice (!·) hf
  · exact unary_choice (!·) hg
  · exact unary_choice (fun _ => false) hf
  · exact unary_choice (fun _ => true) hf

-- A bit set represents membership during kernel reduction.
private def pack : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| pack xs

private def has (p x : Nat) : Bool := ((p >>> x) &&& 1) == 1

private theorem has_iff (x : Nat) (ws : List Nat) : has (pack ws) x = true ↔ x ∈ ws := by
  rw [has, beq_iff_eq, Nat.and_one_is_mod, Nat.mod_two_eq_one_iff_testBit_zero,
    Nat.testBit_shiftRight, Nat.add_zero]
  induction ws with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [pack, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := y)]

private def goal (basic : Bool) (ws : List Nat) : Bool :=
  let w := pack ws
  let ns := pack (candidates basic ws)
  ws.any fun l =>
    let lp := l ^^^ 0xf0f0
    l != 0 && l != 0xffff && ws.any fun h =>
      let hp := h ^^^ 0xff00 ^^^ (l &&& 0x0f0f)
      has w hp || ((has w lp || hp == lp) && secure hp && has ns hp)

private def solve (basic : Bool) : Nat → List Nat → Bool
  | 0, ws => goal basic ws
  | n+1, ws => goal basic ws || (candidates basic ws).any fun z =>
      secure z && !has (pack ws) z && solve basic n (z::ws)

variable {x y : WordFn}

private theorem swap_valid (h : ValidPair x y) : ValidPair y x :=
  ⟨fun a b => (add_comm _ _).trans (h.1 a b), h.2.2, h.2.1⟩

private theorem low_nonconstant (h : ValidPair x y) :
    code (bit x 0) ≠ 0 ∧ code (bit x 0) ≠ 0xffff := by
  have h0 := (h.bijective 0).surjective
  obtain ⟨a, ha⟩ := h0 0
  obtain ⟨b, hb⟩ := h0 1
  change x a (a ^^^ 0) = 0 at ha
  change x b (b ^^^ 0) = 1 at hb
  have ne (v : Bool) : bit x 0 ≠ (fun _ _ => v) := by
    intro he
    have eq : bit x 0 a (a ^^^ 0) = bit x 0 b (b ^^^ 0) := by rw [he]
    rw [bit, bit, ha, hb] at eq
    contradiction
  exact ⟨fun he => ne false (code_injective (he.trans (by decide))),
    fun he => ne true (code_injective (he.trans (by decide)))⟩

private theorem formulas (h : ValidPair x y) :
    code (bit y 0) = code (bit x 0) ^^^ 0xf0f0 ∧
    code (bit y 1) = code (bit x 1) ^^^ 0xff00 ^^^ (code (bit x 0) &&& 0x0f0f) := by
  have sum : ∀ c d : BitVec 2,
      d.getLsbD 0 = (c.getLsbD 0 ^^ (c+d).getLsbD 0) ∧
      d.getLsbD 1 = (c.getLsbD 1 ^^ (c+d).getLsbD 1 ^^
        (c.getLsbD 0 && !(c+d).getLsbD 0)) := by decide
  have f (a b : BitVec 2) := sum (x a b) (y a b)
  simp only [h.1] at f
  let s := fun i => bit (k := 2) (· ^^^ ·) i
  have lo : bit y 0 = fun a b => bit x 0 a b ^^ s 0 a b :=
    funext fun a => funext fun b => (f a b).1
  have hi : bit y 1 = fun a b =>
      bit x 1 a b ^^ s 1 a b ^^ (bit x 0 a b && !s 0 a b) :=
    funext fun a => funext fun b => (f a b).2
  rw [lo, hi, code_xor, code_xor, code_xor, code_and,
    show code (s 0) = 0xf0f0 by unfold s; decide, show code (s 1) = 0xff00 by unfold s; decide,
    show code (fun a b => !s 0 a b) = 0x0f0f by unfold s; decide]
  exact ⟨rfl, rfl⟩

private theorem different (h : ValidPair x y) :
    code (bit x 0) ≠ code (bit y 0) ∧ code (bit x 1) ≠ code (bit y 1) := by
  have diff : ∀ c d : BitVec 2, c + d = 3 →
      c.getLsbD 0 ≠ d.getLsbD 0 ∧ c.getLsbD 1 ≠ d.getLsbD 1 := by decide
  have e := diff (x 0 3) (y 0 3) (h.1 0 3)
  exact ⟨fun he => e.1 (congrFun (congrFun (code_injective he) 0) 3),
    fun he => e.2 (congrFun (congrFun (code_injective he) 0) 3)⟩

-- Select either orientation of a pair. At least one member precedes the last gate.
private theorem pick (hu : u ∈ z :: ws) (hv : v ∈ z :: ws) (hne : u ≠ v) :
    u ∈ ws ∨ v ∈ ws := by
  simp only [List.mem_cons] at hu hv
  exact hu.imp_left (fun h => hv.resolve_left (fun e => hne (h.trans e.symm))) |>.symm

private def Covers (x y : WordFn) (ws : List Nat) : Prop :=
  code (bit x 0) ∈ ws ∧ code (bit x 1) ∈ ws ∧ code (bit y 0) ∈ ws ∧ code (bit y 1) ∈ ws

private theorem goal_low (h : ValidPair x y) (hz : z ∈ candidates basic ws)
    (out : Covers x y (z :: ws)) (hl : code (bit x 0) ∈ ws) : goal basic ws = true := by
  obtain ⟨_, hu, ht, hv⟩ := out
  obtain ⟨h0, h1⟩ := low_nonconstant h
  obtain ⟨lo, hi⟩ := formulas h
  apply List.any_eq_true.mpr
  refine ⟨_, hl, Bool.and_eq_true_iff.mpr ⟨by simp [h0, h1], ?_⟩⟩
  apply List.any_eq_true.mpr
  have finish (u v : Nat) (hu : u ∈ ws) (hv : v ∈ z :: ws) (hs : secure v = true)
      (he : v = u ^^^ 0xff00 ^^^ (code (bit x 0) &&& 0x0f0f)) :
      ∃ r ∈ ws, let p := r ^^^ 0xff00 ^^^ (code (bit x 0) &&& 0x0f0f)
                (has (pack ws) p || ((has (pack ws) (code (bit x 0) ^^^ 0xf0f0) ||
                  p == (code (bit x 0) ^^^ 0xf0f0)) && secure p && has (pack (candidates basic ws)) p))
                  = true := by
    refine ⟨u, hu, ?_⟩
    simp only [← he, ← lo, Bool.or_eq_true, Bool.and_eq_true, has_iff, beq_iff_eq]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inr ⟨⟨(List.mem_cons.mp ht).symm.imp_right Eq.symm, hs⟩, hz⟩
    · exact .inl hv
  rcases pick hu hv (different h).2 with h₁ | h₁
  · exact finish _ _ h₁ hv (secure_code (h.2.2.map (·.getLsbD 1))) hi
  · apply finish _ _ h₁ hu (secure_code (h.2.1.map (·.getLsbD 1)))
    rw [hi, Nat.xor_assoc _ 0xff00, Nat.xor_assoc _ 0xff00, Nat.xor_assoc,
      Nat.xor_self, Nat.xor_zero]

private theorem goal_last (h : ValidPair x y) (hz : z ∈ candidates basic ws)
    (out : Covers x y (z :: ws)) : goal basic ws = true := by
  rcases pick out.1 out.2.2.1 (different h).1 with hl | hl
  · exact goal_low h hz out hl
  · exact goal_low (swap_valid h) hz ⟨out.2.2.1, out.2.2.2, out.1, out.2.1⟩ hl

private def Available (fs : List (BitFn 2)) (ws : List Nat) : Prop :=
  ∀ f ∈ fs, code f ∈ ws

private theorem covered {fs : List (BitFn 2)} (p : Program basic x y 0 fs)
    (ha : Available fs ws) : Covers x y ws := by
  cases p with
  | done h => exact ⟨ha _ h.1, ha _ h.2.1, ha _ h.2.2.1, ha _ h.2.2.2⟩

-- The same table may serve any number of later arguments, including both arguments
-- of one operation. Discarding a duplicate therefore preserves availability.
private theorem solve_of_program {m : Nat} {fs : List (BitFn 2)}
    (h : ValidPair x y) (p : Program basic x y m fs)
    (n : Nat) (le : m ≤ n + 1) (ha : Available fs ws) : solve basic n ws = true := by
  induction p generalizing n ws with
  | done out =>
    have hg : goal basic ws = true := by
      apply goal_last h (show 0 ∈ candidates basic ws from .head _)
      exact ⟨.tail _ (ha _ out.1), .tail _ (ha _ out.2.1),
        .tail _ (ha _ out.2.2.1), .tail _ (ha _ out.2.2.2)⟩
    cases n <;> simp [solve, hg]
  | @step m fs op f g ho hf hg hi next ih =>
    let z := code (gate op f g)
    by_cases old : z ∈ ws
    · apply ih n (by omega)
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact old
      · exact ha a hm
    have hz := (gate_choice ho (ha _ hf) (ha _ hg)).resolve_left old
    have ha' : Available (gate op f g :: fs) (z :: ws) := by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .head _
      · exact .tail _ (ha a hm)
    cases n with
    | zero =>
      obtain rfl : m = 0 := by omega
      exact goal_last h hz (covered next ha')
    | succ n =>
      rw [solve, Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨z, hz, Bool.and_eq_true_iff.mpr ⟨?_, ih n (by omega) ha'⟩⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨secure_code hi, Bool.eq_false_iff.mpr (mt (has_iff _ _).mp old)⟩

private def start : List Nat := [0xaaaa, 0xcccc, 0x5a5a, 0x33cc]

private theorem necessary (n : Nat) (h : Fits basic (n+1)) : solve basic n start = true := by
  obtain ⟨x, y, h, m, hm, p⟩ := h
  apply solve_of_program h p n hm
  intro f hf
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> decide

private theorem binary_bound : solve false 2 start = false := by decide +kernel

private theorem basic_bound : solve true 3 start = false := by decide +kernel

/-- The exact minimum over all valid output pairs and all binary gates is four. -/
theorem binary_minimum (n : Nat) : Fits false n ↔ 4 ≤ n := by
  refine ⟨?_, four n⟩
  rintro ⟨x, y, h, m, hm, p⟩
  by_contra! lt
  have he := necessary (basic := false) 2 ⟨x, y, h, m, by omega, p⟩
  rw [binary_bound] at he
  contradiction

/-- The exact minimum over all valid pairs with constants, NOT, XOR and AND is five. -/
theorem basic_minimum (n : Nat) : Fits true n ↔ 5 ≤ n := by
  refine ⟨?_, five n⟩
  rintro ⟨x, y, h, m, hm, p⟩
  by_contra! lt
  have he := necessary (basic := true) 3 ⟨x, y, h, m, by omega, p⟩
  rw [basic_bound] at he
  contradiction

end MaskingTest.RandomFreeB2AAlt.Minimum
