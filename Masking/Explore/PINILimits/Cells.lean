/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Layers

/-!
# Three pairwise independent masks

Each cell uses its index and the next index. One wire of that cell is a
function of the local input and a mask translated by a bit of both inputs.
Two wires in the same cell can request both indices. Two wires in different
cells use independent mask bits. A probe of the raw word uses one request
and allows the second probe to request both indices of its cell.
-/

@[expose] public section

namespace Masking.PINILimits.Layers

variable {T X V Y : Type}

/-- Any two distinct mask bits can be toggled independently by a permutation. -/
def Independent (m : Fin 3 → T → Bool) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, ∃ e : T ≃ T, ∀ r,
    m i (e r) = (m i r ^^ a) ∧ m j (e r) = (m j r ^^ b)

/-- A wire from one cell uses one translated mask bit. -/
def Cell (m : Fin 3 → T → Bool) (i : Fin 3) (f : (Fin 3 → X) → T → V) : Prop :=
  ∃ (shift : X → X → Bool) (obs : X → Bool → V),
    ∀ x r, f x r = obs (x i) (m i r ^^ shift (x i) (x (i + 1)))

/-- A probe can read the tape or one wire from any cell. -/
def Probe (m : Fin 3 → T → Bool) (f : (Fin 3 → X) → T → V) : Prop :=
  (∃ g : T → V, ∀ x r, f x r = g r) ∨ ∃ i, Cell m i f

variable {m : Fin 3 → T → Bool} {i j : Fin 3} {f : (Fin 3 → X) → T → V}
  {g : (Fin 3 → X) → T → Y}

/-- Test the two possible orders of a bit for each pair of local inputs. -/
def Translates (zero : X) (code : Bool → T) (a : X → X → T → V) : Prop :=
  ∀ u v, ∃ d : Bool, ∀ b, a u v (code b) = a u zero (code (b ^^ d))

/-- A local truth table supplies the translated mask and the observation function. -/
theorem cell_of_translates {zero : X} {code : Bool → T} {a : X → X → T → V}
    (h : Translates zero code a) (i : Fin 3) (pad : Fin 3 → T → T)
    (he : ∀ i r, pad i r = code (m i r)) :
    Cell m i (fun x r => a (x i) (x (i+1)) (pad i r)) := by
  choose d hd using h
  refine ⟨d,fun u b => a u zero (code b),fun x r => ?_⟩
  dsimp only
  rw [he, hd]

/-- A function of the tape alone is an allowed observation. -/
theorem raw (m : Fin 3 → T → Bool) (b : T → V) :
    Probe (X := X) m (fun _ r => b r) := .inl ⟨b,fun _ _ => rfl⟩

/-- A function of one input is an allowed observation. -/
theorem localInput (m : Fin 3 → T → Bool) (i : Fin 3) (b : X → V) :
    Probe m (fun x _ => b (x i)) :=
  .inr ⟨i,fun _ _ => false,fun u _ => b u,fun _ _ => rfl⟩

private theorem Cell.same (hf : Cell m i f) {x x' : Fin 3 → X}
    (h₁ : x i = x' i) (h₂ : x (i+1) = x' (i+1)) (r : T) : f x' r = f x r := by
  obtain ⟨a,b,h⟩ := hf
  rw [h,h,h₁,h₂]

private theorem Cell.distinct (hm : Independent m) (hf : Cell m i f) (hg : Cell m j g)
    (hne : i ≠ j) : Match i j f g := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  intro x y hi hj
  obtain ⟨e,he⟩ := hm i j hne (a (x i) (x (i+1)) ^^ a (y i) (y (i+1)))
    (c (x j) (x (j+1)) ^^ c (y j) (y (j+1)))
  have cancel : ∀ s t u : Bool, (s ^^ (t ^^ u) ^^ u) = (s ^^ t) := by decide
  refine ⟨e,fun r => ?_⟩
  rw [ha,ha,hc,hc,(he r).1,(he r).2,cancel,cancel,hi,hj]
  exact ⟨rfl,rfl⟩

private theorem Cell.one (hm : Independent m) (hf : Cell m i f) : Match i i f f := by
  obtain ⟨a,b,ha⟩ := hf
  intro x y hi _
  have ne : ∀ t : Fin 3, t ≠ t + 1 := by decide
  obtain ⟨e,he⟩ := hm i (i+1) (ne i) (a (x i) (x (i+1)) ^^ a (y i) (y (i+1))) false
  have cancel : ∀ s t u : Bool, (s ^^ (t ^^ u) ^^ u) = (s ^^ t) := by decide
  refine ⟨e,fun r => ?_⟩
  rw [ha,ha,(he r).1,cancel,hi]
  exact ⟨rfl,rfl⟩

private theorem Cell.mixed (hm : Independent m) (hf : Cell m i f) (hg : Probe m g) :
    ∃ j, Match i j f g := by
  rcases hg with ⟨b,hb⟩ | ⟨j,hcell⟩
  · exact ⟨i+1,fun _ _ hi hj =>
      ⟨Equiv.refl _,fun r => ⟨hf.same hi hj r, (hb _ r).trans (hb _ r).symm⟩⟩⟩
  · by_cases he : i = j
    · subst j
      exact ⟨i+1,fun _ _ hi hj =>
        ⟨Equiv.refl _,fun r => ⟨hf.same hi hj r,hcell.same hi hj r⟩⟩⟩
    · exact ⟨j,hf.distinct hm hcell he⟩

/-- Each layer of cells has a certificate for order two. -/
theorem valid_cells (hm : Independent m) {out : Fin 3 → (Fin 3 → X) → T → Y}
    (ho : ∀ i, Cell m i (out i)) : Valid (V := V) (Probe m) out := by
  constructor
  · rintro _ (⟨b,hb⟩ | ⟨i,hi⟩)
    · refine ⟨0,fun x y _ _ => ⟨Equiv.refl _,fun r => ?_⟩⟩
      exact ⟨(hb y r).trans (hb x r).symm,(hb y r).trans (hb x r).symm⟩
    · exact ⟨i,hi.one hm⟩
  · intro u v hu hv
    rcases hu with ⟨a,ha⟩ | ⟨i,hi⟩
    · rcases hv with ⟨b,hb⟩ | ⟨j,hj⟩
      · exact ⟨0,0,fun x y _ _ => ⟨Equiv.refl _,fun r =>
          ⟨(ha y r).trans (ha x r).symm,(hb y r).trans (hb x r).symm⟩⟩⟩
      · exact ⟨j,j+1,fun x y h₁ h₂ => ⟨Equiv.refl _,fun r =>
          ⟨(ha y r).trans (ha x r).symm,hj.same h₁ h₂ r⟩⟩⟩
    · exact ⟨i,hi.mixed hm hv⟩
  · exact fun i _ h => (ho i).mixed hm h
  · intro i j
    by_cases h : i = j
    · subst j
      exact (ho i).one hm
    · exact (ho i).distinct hm (ho j) h

end Masking.PINILimits.Layers
