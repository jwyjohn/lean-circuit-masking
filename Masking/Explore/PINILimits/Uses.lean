/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskCircuit
public import Masking.Explore.PINILimits.RandomSpace

/-!
# Counting uses in binary programs

Work backwards from the outputs. A binary gate replaces its result with
its two arguments. A repeated use of a computed value costs one extra slot.
The initial multiset records each use of each raw port, with aliases merged.
-/

@[expose] public section

namespace Masking.PINILimits.Uses

open TwoBits Multiset Cslib.Circuits

variable {k m n g : ℕ} {d : Bool}

/-- A word on two input shares and a tape of m words. -/
abbrev V (k m : ℕ) := BitVec k → BitVec k → (Fin m → BitVec k) → BitVec k

/-- The first input. -/
def a : V k m := fun x _ _ => x

/-- The second input. -/
def b : V k m := fun _ y _ => y

/-- A random word. -/
def r (i : Fin m) : V k m := fun _ _ t => t i

/-- A raw port with arbitrary multiplicity. -/
def Raw (f : V k m) := f = a ∨ f = b ∨ ∃ i, f = r i

/-- One input can vary while the support of the wire stays fixed. -/
def Good (f : V k m) :=
  (∀ x y t v, ∃ s, f x v s = f x y t) ∨ (∀ y x t u, ∃ s, f u y s = f x y t)

/-- A zero at the origin can be matched after an input change. -/
theorem Good.move {f : V k m} (h : Good f) (hz : f 0 0 0 = 0) :
    ∃ t, f 1 0 t = 0 ∨ f 0 1 t = 0 := by
  rcases h with h | h <;> obtain ⟨t,ht⟩ := h 0 0 0 1
  · exact ⟨t,.inr (ht.trans hz)⟩
  · exact ⟨t,.inl (ht.trans hz)⟩

/-- The three binary operations used in the projection. -/
def op (o : Fin 3) (x y : BitVec k) : BitVec k :=
  match o.val with
  | 0 => x ^^^ y
  | 1 => x + y
  | _ => x - y

/-- One gate with the functions of both arguments. -/
abbrev Gate (k m : ℕ) := Fin 3 × V k m × V k m

/-- Evaluate a gate at the given input and tape. -/
def val (l : Gate k m) : V k m := fun x y t => op l.1 (l.2.1 x y t) (l.2.2 x y t)

/-- A continuation. The first multiset supplies the arguments. The second
records the extra copies needed before the output pair. -/
inductive Net (d : Bool) : Multiset (V k m) → Multiset (V k m) → List (Gate k m) → Prop
  | done (x y : V k m) (h : ∀ u v t, join d (x u v t) (y u v t) = join (!d) u v) :
      Net d (x ::ₘ y ::ₘ 0) 0 []
  | dup {x S U L} (h : Net d (x ::ₘ x ::ₘ S) U L) : Net d (x ::ₘ S) (x ::ₘ U) L
  | step (o : Fin 3) {x y S U L} (hs : Good (val (o,x,y)))
      (h : Net d (val (o,x,y) ::ₘ S) U L) : Net d (x ::ₘ y ::ₘ S) U ((o,x,y) :: L)

/-- A continuation with at most g gates, starting from a pool of functions. -/
def Can (d : Bool) (g : ℕ) (P : V k m → Prop) :=
  ∃ S U L, Net d S U L ∧ L.length ≤ g ∧ ∀ x ∈ S, P x

variable {S U : Multiset (V k m)} {L : List (Gate k m)} {P Q : V k m → Prop}

/-- The inputs and duplicated wires use one slot per gate and one per output. -/
theorem Net.slots (h : Net d S U L) : card S + card U = L.length + 2 := by
  induction h <;> simp_all only [card_cons,card_zero,List.length_cons,List.length_nil] <;> omega

/-- Shrink the multiplicity of a function by adding duplication steps. -/
theorem Net.collect (h : Net d S U L) (z : V k m) (hz : z ∈ S) :
    ∃ T W, Net d (z ::ₘ T) W L ∧ ∀ x ∈ T, x ∈ S ∧ x ≠ z := by
  obtain ⟨T,rfl⟩ := exists_cons_of_mem hz
  suffices ∀ n : ℕ, ∀ T W, card T = n → Net d (z ::ₘ T) W L →
      ∃ A B, Net d (z ::ₘ A) B L ∧ ∀ x ∈ A, x ∈ z ::ₘ T ∧ x ≠ z from this _ _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T W ht hn
    by_cases he : z ∈ T
    · obtain ⟨T,rfl⟩ := exists_cons_of_mem he
      obtain ⟨A,B,ha,hw⟩ := ih (card T) (by rw [card_cons] at ht; omega) T _ rfl hn.dup
      exact ⟨A,B,ha,fun x hx => ⟨mem_cons_of_mem (hw x hx).1,(hw x hx).2⟩⟩
    exact ⟨T,W,hn,fun x hx => ⟨mem_cons_of_mem hx,fun e => he (e ▸ hx)⟩⟩

/-- Enlarge the starting pool or the gate budget. -/
theorem Can.mono (h : Can d g P) (hg : g ≤ n) (hi : ∀ x, P x → Q x) : Can d n Q := by
  obtain ⟨S,U,L,hn,hl,hs⟩ := h
  exact ⟨S,U,L,hn,hl.trans hg,fun x hx => hi x (hs x hx)⟩

/-- Charge a gate only when its result is needed. -/
theorem Can.gate {x y : V k m} (o : Fin 3) (hx : P x) (hy : P y) (hs : Good (val (o,x,y)))
    (h : Can d g fun f => P f ∨ f = val (o,x,y)) : Can d (g+1) P := by
  obtain ⟨S,U,L,hn,hl,hS⟩ := h
  by_cases he : val (o,x,y) ∈ S
  · obtain ⟨T,W,ht,hw⟩ := hn.collect _ he
    refine ⟨_,_,_,.step o hs ht,by simpa using hl,?_⟩
    simp only [forall_mem_cons]
    exact ⟨hx,hy,fun z hz => (hS z (hw z hz).1).resolve_right (hw z hz).2⟩
  exact ⟨S,U,L,hn,by omega,fun x hx => (hS x hx).resolve_right fun e => he (e ▸ hx)⟩

private def tr (p : Program (wordSignature k) n g) (X : Fin n → V k m)
    (w : Wire n g) : V k m := fun u v t => p.trace (wordInterp k) (fun i => X i u v t) w

private theorem extend {l : ℕ} (o : WordOp k) (ho : outsideBinary o = false)
    (X : Fin ((wordSignature k).Arity o) → V k m) (hx : ∀ i, P (X i))
    (hs : Good (fun u v t => wordInterp k o fun i => X i u v t))
    (h : Can d l fun f => P f ∨ f = fun u v t => wordInterp k o fun i => X i u v t) :
    Can d (l+1) P := by
  cases o <;> simp only [outsideBinary,Bool.true_eq_false] at ho
  · exact Can.gate 0 (hx 0) (hx 1) hs h
  · exact Can.gate 1 (hx 0) (hx 1) hs h
  · exact Can.gate 2 (hx 0) (hx 1) hs h

private theorem walk (p : Program (wordSignature k) n g) (X : Fin n → V k m)
    (hb : countOps p outsideBinary = 0) (hX : ∀ i, Raw (X i))
    (hm : ∀ w, Good (tr p X w)) :
    (∀ w, tr p X w 0 0 0 = 0) ∧
      ∀ l, Can d l (fun f => ∃ w, tr p X w = f) → Can d (l + g) (Raw (k := k) (m := m)) := by
  induction p with
  | empty =>
    have raw (w) : Raw (tr (.empty : Program (wordSignature k) n 0) X w) := by
      cases w with
      | input i => exact hX i
      | gate j => exact j.elim0
    constructor
    · intro w
      rcases raw w with he | he | ⟨i,he⟩ <;> rw [he] <;> rfl
    · intro l h
      apply h.mono le_rfl
      rintro _ ⟨w,rfl⟩
      exact raw w
  | @gate g p l ih =>
    rw [countOps_gate] at hb
    have ho : outsideBinary l.op = false := by
      cases he : outsideBinary l.op <;> simp [he] at hb ⊢
    have prior (w : Wire n g) : tr (p.gate l) X w.castSucc = tr p X w := by
      funext u v t
      exact Program.trace_gate_castSucc _ _ _ _ _
    obtain ⟨hz,ih⟩ := ih (by omega) (fun w => (prior w) ▸ hm w.castSucc)
    let A := fun i => tr p X (l.wires i)
    have eq : tr (p.gate l) X (.gate (Fin.last g)) =
        fun u v t => wordInterp k l.op fun i => A i u v t := by
      funext u v t
      exact Program.eval_gate_last _ _ _ _
    have zero : tr (p.gate l) X (.gate (Fin.last g)) 0 0 0 = 0 := by
      rw [eq]
      have e : (fun i => A i 0 0 0) = 0 := funext fun i => hz _
      change wordInterp k l.op (fun i => A i 0 0 0) = 0
      rw [e]
      generalize l.op = o at ho ⊢
      cases o <;> simp [outsideBinary,wordInterp] at ho ⊢
    constructor
    · intro w
      induction w using Wire.lastCases with
      | castSucc w => rw [prior]; exact hz w
      | last => exact zero
    intro j h
    rw [show j+(g+1) = j+1+g by omega]
    apply ih
    refine extend l.op ho A (fun i => ⟨l.wires i,rfl⟩) ?_ (h.mono le_rfl ?_)
    · have q := hm (.gate (Fin.last g))
      rw [eq] at q
      exact q
    · rintro _ ⟨w,rfl⟩
      induction w using Wire.lastCases with
      | castSucc w => exact .inl ⟨w,(prior w).symm⟩
      | last => exact .inr eq

/-- Convert the actual trace of a circuit to a binary continuation.
The layout can omit or repeat ports. -/
theorem from_circuit (d : Bool) (c : A2BCircuit k) (hw : c.WellFormed)
    (hb : c.countOps outsideBinary = 0)
    (hc : ∀ x t, join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join (!d) (x 0 0) (x 0 1))
    (hs : IsPINI (c.toGadget (wordInterp k)) 1) :
    Can d c.size (Raw (k := k) (m := c.randCount)) := by
  let X : Fin c.inputCount → V k c.randCount := fun i u v t => c.inputVec (fun _ => ![u,v]) t i
  have hx (i) : Raw (X i) := by
    unfold X MaskedCircuit.inputVec
    cases c.src i with
    | inl p =>
      obtain ⟨_,j⟩ := p
      fin_cases j
      · exact .inl rfl
      · exact .inr (.inl rfl)
    | inr i => exact .inr (.inr ⟨i,rfl⟩)
  have hm (w : Wire c.inputCount c.size) : Good (tr c.program X w) := by
    obtain ⟨S,hS,h⟩ := ((isPINI_one_iff_wire _).mp hs).1 (some w)
    let x (u v : BitVec k) := fun _ : Fin 1 => ![u,v]
    by_cases h₀ : (0 : Fin 2) ∈ S
    · left
      intro u v t z
      obtain ⟨e,ee⟩ := (h (x u v) (x u z) (by
        intro _ j hj
        rw [Finset.card_le_one.mp hS _ hj _ h₀]
        rfl)).exists_equiv
      exact ⟨_,ee t⟩
    · right
      intro v u t z
      obtain ⟨e,ee⟩ := (h (x u v) (x z v) (by
        intro _ j hj
        fin_cases j
        · exact (h₀ hj).elim
        · rfl)).exists_equiv
      exact ⟨_,ee t⟩
  obtain ⟨w,ew⟩ := Option.isSome_iff_exists.mp (hw 0 0)
  obtain ⟨v,ev⟩ := Option.isSome_iff_exists.mp (hw 0 1)
  rw [← Nat.zero_add c.size]
  apply (walk (d := d) c.program X hb hx hm).2
  refine ⟨_,_,_,.done (tr c.program X w) (tr c.program X v) ?_,le_rfl,?_⟩
  · intro u v t
    have he := hc (fun _ => ![u,v]) t
    simp only [Gadget.output_apply,MaskedCircuit.toGadget_out,ew,ev] at he
    exact he
  · simp only [forall_mem_cons]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,by simp⟩

end Masking.PINILimits.Uses
