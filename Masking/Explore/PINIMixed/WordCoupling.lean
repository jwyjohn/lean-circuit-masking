/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Stage

/-!
# A common index set for all columns of HPC2

The bit simulator chooses the indices before it sees the bit values.
Apply it at each position, then pack the shifts into a word permutation.
Both registered terms of a cross product agree under this permutation.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Product

open HPC2

variable {n k : ℕ}

/-- Tape length for unordered pairs. -/
def pairs (n : ℕ) := n * (n - 1) / 2

/-- Port of a pair of distinct indices. -/
def slot (i j : Fin n) (h : i ≠ j) : Fin (pairs n) :=
  ⟨pairId i j, pairId_lt i.isLt j.isLt fun e => h (Fin.ext e)⟩

/-- Both orders use the same port. -/
theorem slot_swap {i j : Fin n} (h : i ≠ j) : slot j i h.symm = slot i j h :=
  Fin.ext (pairId_comm _ _)

/-- The label can read the incoming cones at its row index. -/
def need : Label n → Fin n
  | .out i | .cross i _ _ _ => i

/-- One matrix entry of the multiplication. -/
def entry (x : Data n k (Fin 2)) (r : Tape k (pairs n)) (i j : Fin n) : BitVec k :=
  if h : i = j then x 0 i &&& x 1 i else r (slot i j h) ^^^ (x 0 i &&& x 1 j)

/-- The two registered parts XOR to one off-diagonal entry. -/
theorem combine (x y r : BitVec k) :
    (~~~x &&& r) ^^^ (x &&& (y ^^^ r)) = r ^^^ (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases r.getLsbD i <;> rfl

/-- The additional signals of a label. The incoming cones account for both local shares. -/
def see (l : Label n) (x : Data n k (Fin 2)) (r : Tape k (pairs n))
    (y : Data n k (Fin 2)) (s : Tape k (pairs n)) : Prop :=
  match l with
  | .out i => ∀ j, entry x r i j = entry y s i j
  | .cross i j h false => r (slot i j h) = s (slot i j h)
  | .cross i j h true => x 1 j ^^^ r (slot i j h) = y 1 j ^^^ s (slot i j h)

/-- An equal entry and equal row share determine both registered parts separately. -/
theorem parts {x y : Data n k (Fin 2)} {r s : Tape k (pairs n)} {i j : Fin n} (h : i ≠ j)
    (ha : x 0 i = y 0 i) (he : see (.out i) x r y s) :
    (~~~(x 0 i) &&& r (slot i j h)) = (~~~(y 0 i) &&& s (slot i j h)) ∧
    (x 0 i &&& (x 1 j ^^^ r (slot i j h))) = (y 0 i &&& (y 1 j ^^^ s (slot i j h))) := by
  have e := he j
  simp only [entry, dite_eq_right h, ha] at e
  rw [ha]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro u hu <;>
    have eq := congrArg (fun a => BitVec.getLsbD a u) e <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hu,
      decide_true, Bool.true_and] at eq ⊢ <;>
    cases hh : (y 0 i).getLsbD u <;> simp [hh, Bool.xor_comm] at eq ⊢ <;> exact eq

/-- The shared pair masks cancel in the XOR of all rows. -/
theorem total (x : Data n k (Fin 2)) (r : Tape k (pairs n)) :
    xorSum (fun i => xorSum (entry x r i)) = xorSum (x 0) &&& xorSum (x 1) := by
  refine ISW.xorSum_matrix _ _ _ (fun i => by simp [entry]) ?_
  intro i j hij
  have h : i ≠ j := Fin.ne_of_lt hij
  simp only [entry, dite_eq_right h, dite_eq_right h.symm, slot_swap h]
  rw [BitVec.xor_comm (r _) (x 0 i &&& _), BitVec.xor_assoc, ← BitVec.xor_assoc (r _),
    BitVec.xor_self, BitVec.zero_xor]

/-- The balanced HPC2 stage delays the first operand by one register per row. -/
def model (n k : ℕ) : Model n k (Fin 2) (Fin 1) where
  r := pairs n
  g := n * (5 + 9 * (n - 1))
  q := n * (3 + 4 * (n - 1))
  d := 2
  run x r _ i := xorSum (entry x r i)
  Lab := Label n
  need := need
  out := .out
  index _ := rfl
  view := see
  raw j := by
    obtain ⟨a,b,hab,hb,hp⟩ := exists_pair j.isLt
    let i : Fin n := ⟨a, by omega⟩
    let l : Fin n := ⟨b, hb⟩
    have h : i ≠ l := Fin.ne_of_lt hab
    refine ⟨.cross i l h false, fun x r y s e => ?_⟩
    rw [← show slot i l h = j from Fin.ext hp]
    exact e

private theorem covers {P : Finset (Label n)} {A B : Finset (Fin n)}
    (sim : ∀ a b a' b' : Fin n → Bool, (∀ i ∈ A ∪ B, a i = a' i ∧ b i = b' i) →
      ∃ δ : ℕ → Bool, (∀ e ∈ P, e.Keeps a b a' b' δ) ∧
        ∀ i ∈ A, (Label.out i).Keeps a b a' b' δ) (l) (hl : l ∈ P) : need l ∈ A ∪ B := by
  by_contra h
  obtain ⟨_,e,_⟩ := sim (fun _ => false) (fun _ => false) (fun i => decide (i = need l))
    (fun _ => false) (fun i hi => by simp [show i ≠ need l by rintro rfl; contradiction])
  have t := e l hl
  cases l <;> simp [need, Label.Keeps] at t

private theorem pack (f : Fin k → Bool) :
    ∃ w : BitVec k, ∀ j : Fin k, w.getLsbD j = f j := by
  have h : Function.Bijective (fun (w : BitVec k) (j : Fin k) => w.getLsbD j) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ he => BitVec.eq_of_getLsbD_eq fun i hi => congrFun he ⟨i,hi⟩, ?_⟩
    rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨w,hw⟩ := h.2 f
  exact ⟨w, congrFun hw⟩

private theorem keeps (x y : Data n k (Fin 2)) (r : Tape k (pairs n))
    (δ : Fin k → ℕ → Bool) (z : Fin (pairs n) → BitVec k)
    (hz : ∀ j (u : Fin k), (z j).getLsbD u = δ u j)
    (l : Label n) (h : ∀ u : Fin k, l.Keeps (fun i => (x 0 i).getLsbD u)
      (fun i => (x 1 i).getLsbD u) (fun i => (y 0 i).getLsbD u)
      (fun i => (y 1 i).getLsbD u) (δ u)) :
    see l x r y (fun j => r j ^^^ z j) := by
  have bit (a b c d : Bool) : (d ^^ (a && b)) = ((d ^^ (a && (b ^^ c))) ^^ (a && c)) := by
    revert a b c d
    decide
  cases l with
  | out i =>
    intro j
    apply BitVec.eq_of_getLsbD_eq
    intro u hu
    obtain ⟨ha,hb,he⟩ := h ⟨u,hu⟩
    by_cases hij : i = j
    · simp only [entry, dite_eq_left hij, BitVec.getLsbD_and]
      exact congrArg₂ (· && ·) ha hb
    · have e := (hz (slot i j hij) ⟨u,hu⟩).trans (he j hij)
      simp only [entry, dite_eq_right hij, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      change (z _).getLsbD u = ((x 0 i).getLsbD u && _) at e
      change (x 0 i).getLsbD u = (y 0 i).getLsbD u at ha
      rw [e, ← ha]
      exact bit _ _ _ _
  | cross i j hij t =>
    cases t <;> apply BitVec.eq_of_getLsbD_eq <;> intro u hu <;>
      have e := (hz (slot i j hij) ⟨u,hu⟩).trans (h ⟨u,hu⟩).2.2 <;>
      simp only [BitVec.getLsbD_xor, Bool.false_and, Bool.true_and] at e ⊢ <;> rw [e]
    · simp
    · cases (x 1 j).getLsbD u <;> cases (y 1 j).getLsbD u <;> simp

/-- One common request and one permutation of the entire word tape. -/
theorem simulate (n k : ℕ) : (model n k).Sim := by
  intro P A _
  obtain ⟨B,hB,sim⟩ := exists_shift P A
  refine ⟨B,hB,covers sim,fun x y h => ?_⟩
  have each (u : Fin k) := sim (fun i => (x 0 i).getLsbD u) (fun i => (x 1 i).getLsbD u)
    (fun i => (y 0 i).getLsbD u) (fun i => (y 1 i).getLsbD u)
    (fun i hi => by rw [h 0 i hi, h 1 i hi]; exact ⟨rfl,rfl⟩)
  choose δ hδ using each
  choose z hz using fun j : Fin (pairs n) => pack (fun u => δ u j)
  let e := Function.Involutive.toPerm (fun (r : Tape k (pairs n)) j => r j ^^^ z j)
    (fun r => funext fun j => by simp [BitVec.xor_assoc])
  exact ⟨e, fun r => ⟨fun l hl => keeps x y r δ z hz l (fun u => (hδ u).1 l hl),
    fun i hi => keeps x y r δ z hz (.out i) (fun u => (hδ u).2 i hi)⟩⟩

end Masking.PINIMixed.Pipeline.Product
