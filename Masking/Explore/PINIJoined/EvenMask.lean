/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight
public import Masking.Explore.PINIConv.EvenB2A
public import Masking.LowerBounds.Refresh.Uniformity

/-!
# Uniform even masks and the wires of a two-share conversion

The input at position 2 supplies one random word. Remove just that wire.
If every remaining wire depends on the random word through its left shift,
the resulting gadget can sample an even word directly. All retained wire
values agree on matching tapes, including the default wire.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits Cslib.Circuits
open Word (valAt)

variable {k : ℕ}

/-- The even mask obtained from a word. -/
def shiftMask (r : BitVec k) : EvenWord k := ⟨r <<< 1, by simp [par]⟩

/-- A canonical random word for an even mask. -/
theorem shiftMask_preimage (m : EvenWord k) : (m.val >>> 1) <<< 1 = m.val := by
  ext i hi
  by_cases h : i = 0
  · subst i
    have hm := m.property
    simp only [par, BitVec.getLsbD_eq_getElem hi] at hm
    simp [hm]
  · have : 1 ≤ i := by omega
    simp [this, hi, h]

/-- Translation of the input word matches the fibres of any two even masks. -/
theorem shiftMask_uniform (k : ℕ) : IsUniform (shiftMask (k := k)) := by
  apply isUniform_of_count_eq
  intro u v
  obtain ⟨w, hw⟩ := exists_add_double_of_par_eq (u.property.trans v.property.symm)
  rw [← count_comp_equiv (Equiv.addRight w) shiftMask v]
  unfold count
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp_apply, Equiv.coe_addRight, Subtype.ext_iff, shiftMask, hw,
    shl_one_eq_two_mul, mul_add, two_mul, add_left_inj]

/-- Each even mask has exactly two preimages at a positive width. -/
theorem shiftMask_count (hk : 1 ≤ k) (m : EvenWord k) : count shiftMask m = 2 := by
  have h := shiftMask_uniform k m
  rw [card_even, card_word, show 2 ^ k = 2 * 2 ^ (k - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hk]] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h

/-- The circuit tape and the smaller sample space give the same law for any
function of the mask. This includes joint observations. -/
theorem sameDist_evenMask {Ω : Type*} [DecidableEq Ω] (f : EvenWord k → Ω) :
    SameDist (fun r : Fin 1 → BitVec k => f (shiftMask (r 0))) f := by
  have h := (shiftMask_uniform k).sameDist (isUniform_of_bijective Function.bijective_id)
  exact (sameDist_comp_equiv (Equiv.funUnique (Fin 1) (BitVec k)) (f ∘ shiftMask)).trans
    (h.comp f)

/-- The layout of a two-share conversion with one random input. -/
abbrev Body (k : ℕ) := BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId))

/-- The original wire type with just the random input removed. -/
abbrev KeptWire (size : ℕ) :=
  {w : Option (Wire 3 size) // w ≠ some (.input 2)}

/-- Equality of the shifted words suffices for every wire except input 2. -/
def ShiftInvariant (s : Word.State k 3) : Prop :=
  ∀ (i : ℕ), i < 3 + s.size → i ≠ 2 → ∀ a b r r' : BitVec k, r <<< 1 = r' <<< 1 →
    valAt s (triple a b r) i = valAt s (triple a b r') i

variable (body : Body k)

/-- Both output positions select retained wires. -/
def OutputsKept : Prop :=
  ∀ p j, (MaskedCircuit.build 1 2 2 1 1 body).out p j ≠ some (.input (2 : Fin 3))

/-- Check the output condition from the two wire identifiers. -/
theorem outputsKept_of_run {s : Word.State k 3} {i j : ℕ}
    (e : body.run' = ([[i,j]], s)) (hi : i ≠ 2) (hj : j ≠ 2) : OutputsKept body := by
  intro p l
  have aux (a : ℕ) (ha : a ≠ 2) : resolve 3 body.run'.2.size a ≠ some (.input 2) :=
    fun h => ha (toId_of_resolve h).symm
  simp only [MaskedCircuit.build, e]
  rw [Subsingleton.elim p 0]
  fin_cases l
  · exact aux i hi
  · exact aux j hj

variable (ho : OutputsKept body)

/-- Sample an even word and evaluate each retained wire on its canonical preimage. -/
def withEvenMask (ho : OutputsKept body) :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (EvenWord k) (KeptWire body.run'.2.size) where
  wire w x m := (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k)
    x (fun _ => m.val >>> 1) w.val
  out p j := ⟨_, ho p j⟩

/-- On matching tapes every retained wire has its original value. -/
theorem withEvenMask_wire (h : ShiftInvariant body.run'.2) (w : KeptWire body.run'.2.size)
    (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    (withEvenMask body ho).wire w x (shiftMask (ρ 0)) =
      (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k) x ρ w.val := by
  rcases w with ⟨_ | w, hw⟩
  · rfl
  have hi : Wire.toId w < 3 + body.run'.2.size :=
    (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
  have hn : Wire.toId w ≠ 2 := by
    intro he
    apply hw
    rw [← resolve_toId w, he]
    rfl
  have hv (r : Fin 1 → BitVec k) := by
    have h' := Word.wire_val (o := 2) body x r (Wire.toId w)
    rw [resolve_toId, inputs_eq_triple] at h'
    exact h'
  refine (hv (fun _ => (shiftMask (ρ 0)).val >>> 1)).trans (Eq.trans ?_ (hv ρ).symm)
  exact h _ hi hn _ _ _ _ (shiftMask_preimage (shiftMask (ρ 0)))

/-- The entire tuple of retained wires has the same distribution on the two tapes. -/
theorem withEvenMask_joint (h : ShiftInvariant body.run'.2) (x : Fin 1 → Fin 2 → BitVec k) :
    SameDist (fun ρ : Fin 1 → BitVec k => fun w : KeptWire body.run'.2.size =>
        (MaskedCircuit.build 1 2 2 1 1 body).wireValue (wordInterp k) x ρ w.val)
      (fun m => fun w => (withEvenMask body ho).wire w x m) := by
  have he := sameDist_evenMask (fun m w => (withEvenMask body ho).wire w x m)
  simp only [withEvenMask_wire body ho h] at he
  exact he

/-- Gate zero is retained whenever the circuit has a gate. -/
def maskWire {size : ℕ} (h : 0 < size) : KeptWire size :=
  ⟨some (.gate ⟨0,h⟩), by simp⟩

/-- If gate zero computes the shift, its retained wire carries the sampled mask. -/
theorem withEvenMask_first (hs : 0 < body.run'.2.size)
    (hv : ∀ a b r, valAt body.run'.2 (triple a b r) 3 = r <<< 1)
    (x : Fin 1 → Fin 2 → BitVec k) (m : EvenWord k) :
    (withEvenMask body ho).wire (maskWire hs) x m = m.val := by
  have h := Word.wire_val (o := 2) body x (fun _ => m.val >>> 1)
    (Wire.toId (.gate ⟨0,hs⟩ : Wire 3 body.run'.2.size))
  rw [resolve_toId, inputs_eq_triple] at h
  exact h.trans ((hv _ _ _).trans (shiftMask_preimage m))

/-- Decoded correctness transfers to the smaller tape. -/
theorem withEvenMask_implements {e e' : Encoding 2 (BitVec k)}
    (hc : Implements ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k))
      e e' fun s => s) :
    Implements (withEvenMask body ho) e e' fun s => s :=
  fun x m => hc x (fun _ => m.val >>> 1)

/-- Transfer the PINI simulations from the full circuit to the retained wires. -/
theorem withEvenMask_isPINI (h : ShiftInvariant body.run'.2)
    (hp : IsPINI ((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)) 1) (t : ℕ) :
    IsPINI (withEvenMask body ho) t := by
  obtain ⟨hw, hout⟩ := (isPINI_one_iff_wire _).mp hp
  have transfer (w : KeptWire body.run'.2.size) (S : Finset (Fin 2))
      (hs : Simulatable (((MaskedCircuit.build 1 2 2 1 1 body).toGadget (wordInterp k)).wire
        w.val) fun _ => S) :
      Simulatable ((withEvenMask body ho).wire w) fun _ => S := by
    have he (x : Fin 1 → Fin 2 → BitVec k) :=
      sameDist_evenMask ((withEvenMask body ho).wire w x)
    simp only [withEvenMask_wire body ho h] at he
    intro x x' hx
    exact (he x).symm.trans ((hs x x' hx).trans (he x'))
  apply IsPINI.each_order
  refine isPINI_one_of_wire _ (fun w => ?_) (fun j => transfer _ _ (hout j))
  obtain ⟨S, hS, hs⟩ := hw w.val
  exact ⟨S, hS, transfer w S hs⟩

/-- It suffices to compare the two value lists after replacing entry 2 by zero. -/
theorem shiftInvariant_of_values {s : Word.State k 3}
    (vs : BitVec k → BitVec k → BitVec k → List (BitVec k))
    (hv : ∀ a b r, Values s (triple a b r) (vs a b r))
    (he : ∀ a b r r' : BitVec k, r <<< 1 = r' <<< 1 →
      (vs a b r).set 2 0 = (vs a b r').set 2 0) :
    ShiftInvariant s := by
  intro i hi hn a b r r' h
  have eq (u : BitVec k) :
      ((vs a b u).set 2 0)[i]? = some (valAt s (triple a b u) i) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_set, (hv a b u).len]; exact hi),
      List.getElem_set_ne hn.symm, (hv a b u).get]
  apply Option.some.inj
  rw [← eq, ← eq, he a b r r' h]

private theorem invariant_run {s : Word.State k 3} {ids : List (List WireId)}
    (e : body.run' = (ids, s)) (h : ShiftInvariant s) : ShiftInvariant body.run'.2 := by
  rw [e]
  exact h

/-- All 22 gates of the B2A, and both share inputs, factor through the shift. -/
theorem evenB2A_shiftInvariant (k : ℕ) : ShiftInvariant (evenB2ABody k).run'.2 := by
  refine invariant_run (evenB2ABody k) (evenB2A_run k) ?_
  refine shiftInvariant_of_values (s := evenB2AState k)
    (fun a b r => (evenB2AFns k).map fun f => f a b r)
    evenB2A_values ?_
  intro a b r r' h
  simp only [evenB2AFns, List.map_cons, List.map_nil, List.set,
    evV, evW, evS, evF, evU, evA, h]

/-- The two-share B2A with every gate wire and just one even word of randomness. -/
def reducedB2A (k : ℕ) :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (EvenWord k) (KeptWire (evenB2A k).size) :=
  withEvenMask (evenB2ABody k) (outputsKept_of_run _ (evenB2A_run k) (by decide) (by decide))

/-- The first gate of the B2A gadget contains the even mask itself. -/
theorem reducedB2A_mask (x : Fin 1 → Fin 2 → BitVec k) (m : EvenWord k) :
    (reducedB2A k).wire (maskWire (by rw [evenB2A_size]; decide)) x m = m.val := by
  refine withEvenMask_first (evenB2ABody k) _ _ ?_ x m
  intro a b r
  have hv := (evenB2A_values a b r).get 3 (by simp [evenB2AFns])
  simp only [evenB2AFns, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero] at hv
  simpa only [evenB2A_run] using hv

/-- The original B2A wire and its retained copy agree for each input and tape. -/
theorem reducedB2A_wire (w : KeptWire (evenB2A k).size) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin 1 → BitVec k) :
    (reducedB2A k).wire w x (shiftMask (ρ 0)) =
      ((evenB2A k).toGadget (wordInterp k)).wire w.val x ρ :=
  withEvenMask_wire _ _ (evenB2A_shiftInvariant k) w x ρ

/-- The new gadget implements B2A. -/
theorem reducedB2A_implements (k : ℕ) :
    Implements (reducedB2A k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s :=
  withEvenMask_implements (evenB2ABody k) _ (evenB2A_implements k)

/-- The new gadget satisfies PINI at each order. -/
theorem reducedB2A_isPINI (k t : ℕ) : IsPINI (reducedB2A k) t :=
  withEvenMask_isPINI _ _ (evenB2A_shiftInvariant k) (evenB2A_isPINI_one k) t

/-- The retained 22 gates achieve the sharp minimum over all two-share 1-PINI
B2A gadgets with nonempty finite randomness. -/
theorem reducedB2A_optimal (k : ℕ) :
    (evenB2A k).size = 22 ∧
    Implements (reducedB2A k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) ∧
    IsPINI (reducedB2A k) 1 ∧ Fintype.card (EvenWord k) = 2 ^ (k - 1) ∧
    ∀ (R W : Type) [Fintype R] [Nonempty R] [DecidableEq W]
      (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W),
      Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) →
        IsPINI G 1 → Fintype.card (EvenWord k) ≤ Fintype.card R := by
  refine ⟨evenB2A_size k, reducedB2A_implements k, reducedB2A_isPINI k 1, card_even k, ?_⟩
  intro R W _ _ _ G hG hp
  rw [card_even, ← pow_one (2 ^ (k - 1) : ℕ)]
  exact (isLeast_card_isPINI_b2a 1 k).2
    ⟨R, W, inferInstance, inferInstance, inferInstance, G, hG, hp, rfl⟩

end Masking.PINIJoined
