/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Cells

/-!
# Two physical words for four layers with independent tapes

The middle layers use the same input and separate tapes. The final
layer reads both new bits at the next position. It uses the first
correction only at its own position. This permits a probe of the
first and last tapes together, or of both middle tapes together.
-/

@[expose] public section

namespace Masking.PINILimits.Packing

open Layers

/-- The four tapes in evaluation order. -/
abbrev Tape (T : Type) := T × T × T × T

/-- Values before the last layer. The second component of the first pair
is local to its own index in the last layer. -/
abbrev State (X H : Type) := (X × H) × H × H

variable {X T H V : Type} {m : Fin 3 → T → Bool}
  {i : Fin 3} {f : (Fin 3 → X) → T → V}

private theorem adjacent (h : Cell m i f) {x y : Fin 3 → X}
    (hi : x i = y i) (hj : x (i+1) = y (i+1)) (t : T) : f y t = f x t := by
  obtain ⟨d,g,hg⟩ := h
  rw [hg,hg,hi,hj]

private theorem single (hm : Independent m) (h : Cell m i f)
    (x y : Fin 3 → X) (hi : x i = y i) : ∃ e : T ≃ T, ∀ t, f y (e t) = f x t := by
  obtain ⟨d,g,hg⟩ := h
  obtain ⟨e,he⟩ := hm i (i+1) ((by decide : ∀ j : Fin 3, j ≠ j + 1) i)
    (d (x i) (x (i+1)) ^^ d (y i) (y (i+1))) false
  have can : ∀ a b c : Bool, (a ^^ (b ^^ c) ^^ c) = (a ^^ b) := by decide
  refine ⟨e,fun t => ?_⟩
  rw [hg,hg,(he t).1,can,hi]

/-- The result of a middle layer is a translated mask. -/
def Fresh (m : Fin 3 → T → Bool) (i : Fin 3) (f : (Fin 3 → X) → T → H) : Prop :=
  ∃ (d : X → X → Bool) (g : Bool → H), ∀ x t, f x t = g (m i t ^^ d (x i) (x (i+1)))

private theorem Fresh.cell {b : (Fin 3 → X) → T → H} (h : Fresh m i b) :
    Cell m i b := by
  obtain ⟨d,g,hg⟩ := h
  exact ⟨d,fun _ => g,hg⟩

private theorem pair (hm : Independent m) {b : Fin 3 → (Fin 3 → X) → T → H}
    (hb : ∀ j, Fresh m j (b j)) (x y : Fin 3 → X) (i : Fin 3) :
    ∃ e : T ≃ T, ∀ t, b i y (e t) = b i x t ∧ b (i+1) y (e t) = b (i+1) x t := by
  obtain ⟨d,g,hg⟩ := hb i
  obtain ⟨a,u,hu⟩ := hb (i+1)
  obtain ⟨e,he⟩ := hm i (i+1) ((by decide : ∀ j : Fin 3, j ≠ j + 1) i)
    (d (x i) (x (i+1)) ^^ d (y i) (y (i+1)))
    (a (x (i+1)) (x (i+1+1)) ^^ a (y (i+1)) (y (i+1+1)))
  have can : ∀ l p q : Bool, (l ^^ (p ^^ q) ^^ q) = (l ^^ p) := by decide
  refine ⟨e,fun t => ?_⟩
  rw [hg,hg,hu,hu,(he t).1,(he t).2,can,can]
  exact ⟨rfl,rfl⟩

/-- The first correction and the two fresh corrections of the middle layers. -/
structure Data (X H T : Type) (m : Fin 3 → T → Bool) where
  /-- The first correction. -/
  a : Fin 3 → (Fin 3 → X) → T → H
  /-- The first middle correction. -/
  b : Fin 3 → (Fin 3 → X × H) → T → H
  /-- The second middle correction. -/
  c : Fin 3 → (Fin 3 → X × H) → T → H
  /-- Two distinct positions permit independent translations. -/
  ind : Independent m
  /-- A translated bit at the first layer. -/
  ha : ∀ i, Fresh m i (a i)
  /-- A translated bit at the second layer. -/
  hb : ∀ i, Fresh m i (b i)
  /-- A translated bit at the third layer. -/
  hc : ∀ i, Fresh m i (c i)

namespace Data

variable (p : Data X H T m)

/-- Retain the original share and the first correction. -/
def low (i : Fin 3) (x : Fin 3 → X) (s : T) := (x i,p.a i x s)

/-- Retain both middle corrections at each index. -/
def state (x : Fin 3 → X) (r : Tape T) (i : Fin 3) : State X H :=
  let y := fun j => p.low j x r.1
  (y i,p.b i y r.2.1,p.c i y r.2.2.1)

/-- A final observation on the state. -/
def endWire (g : (Fin 3 → State X H) → T → V) (x : Fin 3 → X) (r : Tape T) :=
  g (p.state x r) r.2.2.2

/-- The first middle layer retains the earlier values. -/
def mid (j : Fin 3) (y : Fin 3 → X × H) (s : T) := (y j,p.b j y s)

/-- The second middle layer uses the earlier pair at each index. -/
def high (j : Fin 3) (z : Fin 3 → (X × H) × H) (s : T) : State X H :=
  ((z j).1,(z j).2,p.c j (fun i => (z i).1) s)

/-- Observations on the four stages with independent tapes. -/
def base (g : (Fin 3 → X) → Tape T → V) : Prop :=
  Both (Probe m) p.low (Both (Probe m) p.mid (Both (Probe m) p.high (Probe m))) g

private theorem lowCell (i : Fin 3) : Cell m i (p.low i) := by
  obtain ⟨d,g,hg⟩ := p.ha i
  exact ⟨d,fun x t => (x,g t),fun x r => Prod.ext rfl (hg x r)⟩

private theorem baseValid {o : Fin 3 → (Fin 3 → State X H) → T → V}
    (h : ∀ j, Cell m j (o j)) : Valid (V := V) p.base (fun i => p.endWire (o i)) := by
  have mb (i : Fin 3) : Cell m i (p.mid i) := by
    obtain ⟨d,g,hg⟩ := p.hb i
    exact ⟨d,fun x t => (x,g t),fun x r => Prod.ext rfl (hg x r)⟩
  have mc (i : Fin 3) : Cell m i (p.high i) := by
    obtain ⟨d,g,hg⟩ := p.hc i
    refine ⟨fun x y => d x.1 y.1,fun x t => (x.1,x.2,g t),fun x r => ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (hg _ _))
  exact (valid_cells p.ind p.lowCell).comp
    ((valid_cells p.ind mb).comp ((valid_cells p.ind mc).comp (valid_cells p.ind h)))

/-- A last cell uses only the original share and two middle bits at the next index. -/
def Local (i : Fin 3) (g : (Fin 3 → State X H) → T → V) : Prop :=
  ∀ x y, x i = y i → (x (i+1)).1.1 = (y (i+1)).1.1 → (x (i+1)).2 = (y (i+1)).2 →
    ∀ s, g y s = g x s

/-- First and last tape. -/
def outside (r : Tape T) := (r.1,r.2.2.2)
/-- Both middle tapes. -/
def inside (r : Tape T) := (r.2.1,r.2.2.1)

/-- The extra probe can preserve this tape projection. -/
def fixed (read : Tape T → T × T) (i : Fin 3)
    (g : (Fin 3 → X) → Tape T → V) : Prop :=
  ∀ x y, x i = y i → x (i+1) = y (i+1) →
    ∃ e : Tape T ≃ Tape T, ∀ r, read (e r) = read r ∧ g y (e r) = g x r

/-- A regular wire has a layer certificate and permits either raw probe. -/
def Regular (i : Fin 3) (g : (Fin 3 → X) → Tape T → V) : Prop :=
  p.base g ∧ fixed outside i g ∧ fixed inside i g

/-- A physical probe can read either pair of tapes or a regular wire. -/
def Allowed (g : (Fin 3 → X) → Tape T → V) : Prop :=
  (∃ f : T × T → V, g = fun _ r => f (outside r)) ∨
  (∃ f : T × T → V, g = fun _ r => f (inside r)) ∨ ∃ i, p.Regular i g

/-- A function of the first physical word is an allowed observation. -/
theorem outer (f : T × T → V) : p.Allowed (fun _ r => f (r.1,r.2.2.2)) :=
  .inl ⟨f,rfl⟩

/-- A function of the second physical word is an allowed observation. -/
theorem inner (f : T × T → V) : p.Allowed (fun _ r => f (r.2.1,r.2.2.1)) :=
  .inr (.inl ⟨f,rfl⟩)

/-- A first-layer cell. -/
theorem first (hf : Cell m i f) : p.Allowed (fun x r => f x r.1) := by
  have h (read : Tape T → T × T) : fixed read i (fun x r => f x r.1) :=
    fun _ _ hi hj => ⟨Equiv.refl _,fun t => ⟨rfl,adjacent hf hi hj _⟩⟩
  exact .inr (.inr ⟨i,.inl ⟨f,.inr ⟨i,hf⟩,rfl⟩,h _,h _⟩)

/-- Either middle cell reads only the state of the first layer. -/
theorem middle {g : (Fin 3 → X × H) → T → V} (hg : Cell m i g) (second : Bool) :
    p.Allowed (fun x r => g (fun j => p.low j x r.1)
      (if second then r.2.2.1 else r.2.1)) := by
  refine .inr (.inr ⟨i,?_,?_,?_⟩)
  · cases second
    · exact .inr ⟨_,.inl ⟨g,.inr ⟨i,hg⟩,rfl⟩,rfl⟩
    · have h : Cell m i (fun z : Fin 3 → (X × H) × H => g (fun j => (z j).1)) := by
        obtain ⟨d,v,hv⟩ := hg
        exact ⟨fun a b => d a.1 b.1,fun a => v a.1,fun z r => hv _ _⟩
      exact .inr ⟨_,.inr ⟨_,.inl ⟨_,.inr ⟨i,h⟩,rfl⟩,rfl⟩,rfl⟩
  · intro x y hi hj
    choose e he using fun s => single p.ind hg (fun j => p.low j x s) (fun j => p.low j y s)
      (adjacent (p.lowCell i) hi hj s).symm
    cases second
    · exact ⟨Equiv.prodShear (Equiv.refl T) (fun s => (e s).prodCongr (Equiv.refl _)),
        fun r => ⟨rfl,he _ _⟩⟩
    · exact ⟨Equiv.prodShear (Equiv.refl T) (fun s =>
        (Equiv.refl T).prodCongr ((e s).prodCongr (Equiv.refl T))),fun r => ⟨rfl,he _ _⟩⟩
  · intro x y hi hj
    obtain ⟨e,he⟩ := (valid_cells (V := V) p.ind p.lowCell).outputs i (i+1) x y hi hj
    exact ⟨e.prodCongr (Equiv.refl _),fun r => ⟨rfl,adjacent hg (he r.1).1.symm
      (he r.1).2.symm _⟩⟩

/-- Match a last-layer wire while fixing either physical word. -/
theorem finalCell {g : (Fin 3 → State X H) → T → V} (hg : Cell m i g)
    (hl : Local i g) : p.Regular i (p.endWire g) := by
  refine ⟨.inr ⟨_,.inr ⟨_,.inr ⟨g,.inr ⟨i,hg⟩,rfl⟩,rfl⟩,rfl⟩,?_,?_⟩
  · intro x y hi hj
    choose e he using fun s => pair p.ind p.hb (fun j => p.low j x s) (fun j => p.low j y s) i
    choose d hd using fun s => pair p.ind p.hc (fun j => p.low j x s) (fun j => p.low j y s) i
    let E : Tape T ≃ Tape T := Equiv.prodShear (Equiv.refl T) fun s =>
      (e s).prodCongr ((d s).prodCongr (Equiv.refl T))
    refine ⟨E,fun r => ⟨rfl,hl (p.state x r) (p.state y (E r)) ?_ hj ?_ r.2.2.2⟩⟩
    · exact Prod.ext (adjacent (p.lowCell i) hi hj r.1).symm
        (Prod.ext (he r.1 r.2.1).1.symm (hd r.1 r.2.2.1).1.symm)
    · exact Prod.ext (he r.1 r.2.1).2.symm (hd r.1 r.2.2.1).2.symm
  · intro x y hi hj
    obtain ⟨e,he⟩ := (valid_cells (V := V) p.ind p.lowCell).outputs i (i+1) x y hi hj
    let E := e.prodCongr (Equiv.refl (T × T))
    let unpack (q : T × T × T) : Tape T := (q.1,q.2.1,q.2.2,q.1)
    have eq (q : T × T × T) : p.state x (unpack q) i = p.state y (unpack (E q)) i := by
      have h₁ := (he q.1).1.symm
      have h₂ := (he q.1).2.symm
      exact Prod.ext h₁ (Prod.ext (adjacent (p.hb i).cell h₁ h₂ q.2.1).symm
        (adjacent (p.hc i).cell h₁ h₂ q.2.2).symm)
    choose d hd using fun q => single p.ind hg _ _ (eq q)
    let reassoc : Tape T ≃ (T × T × T) × T :=
      ((Equiv.refl T).prodCongr (Equiv.prodAssoc T T T).symm).trans
        (Equiv.prodAssoc T (T × T) T).symm
    exact ⟨reassoc.trans ((Equiv.prodShear E d).trans reassoc.symm),
      fun r => ⟨rfl,hd (reassoc r).1 r.2.2.2⟩⟩

private theorem fixed.matchRaw {g : (Fin 3 → X) → Tape T → V} {read : Tape T → T × T}
    (h : fixed read i g) (b : T × T → V) : Match i (i+1) g (fun _ t => b (read t)) := by
  intro x y hi hj
  obtain ⟨e,he⟩ := h x y hi hj
  exact ⟨e,fun t => ⟨(he t).2,congrArg b (he t).1⟩⟩

private theorem swap {g h : (Fin 3 → X) → Tape T → V} {j : Fin 3}
    (e : Match i j g h) : Match i j h g := by
  intro x y hi hj
  obtain ⟨d,hd⟩ := e x y hi hj
  exact ⟨d,fun t => (hd t).symm⟩

private theorem twoRaw (a b : Tape T → V) :
    Match 0 0 (fun _ : Fin 3 → X => a) (fun _ => b) :=
  fun _ _ _ _ => ⟨Equiv.refl _,fun _ => ⟨rfl,rfl⟩⟩

/-- The four-layer proof includes raw words, internal wires, and outputs. -/
theorem valid {o : Fin 3 → (Fin 3 → State X H) → T → V}
    (h : ∀ j, Cell m j (o j)) (hl : ∀ j, Local j (o j)) :
    Valid (V := V) p.Allowed (fun i => p.endWire (o i)) := by
  have v := p.baseValid h
  constructor
  · rintro _ (⟨g,rfl⟩ | ⟨g,rfl⟩ | ⟨i,hg⟩)
    · exact ⟨0,twoRaw _ _⟩
    · exact ⟨0,twoRaw _ _⟩
    · exact v.one _ hg.1
  · rintro _ _ (⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨i,ha⟩) (⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨j,hb⟩)
    · exact ⟨0,0,twoRaw _ _⟩
    · exact ⟨0,0,twoRaw _ _⟩
    · exact ⟨j,j+1,swap (fixed.matchRaw hb.2.1 a)⟩
    · exact ⟨0,0,twoRaw _ _⟩
    · exact ⟨0,0,twoRaw _ _⟩
    · exact ⟨j,j+1,swap (fixed.matchRaw hb.2.2 a)⟩
    · exact ⟨i,i+1,fixed.matchRaw ha.2.1 b⟩
    · exact ⟨i,i+1,fixed.matchRaw ha.2.2 b⟩
    · exact v.two _ _ ha.1 hb.1
  · rintro j _ (⟨g,rfl⟩ | ⟨g,rfl⟩ | ⟨l,hg⟩)
    · exact ⟨j+1,fixed.matchRaw (p.finalCell (h j) (hl j)).2.1 g⟩
    · exact ⟨j+1,fixed.matchRaw (p.finalCell (h j) (hl j)).2.2 g⟩
    · exact v.mixed j _ hg.1
  · exact v.outputs

end Data

end Masking.PINILimits.Packing
