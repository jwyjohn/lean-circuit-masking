/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Review.P2.Contracts

/-! # Tape and wire coverage in a mixed network -/

open Masking Masking.PINIMixed Masking.PINIConv Cslib.Circuits

namespace MaskingTest.Review.P3

variable {ι κ : Type} {n k a b : ℕ}

#guard (goubinAdder 0).gates == 26 &&
  (goubinArx 0 0 0 (fun _ => (0 : Fin 1)) 1).net.gates == 42

example (n t : ℕ) :
    IsProbingSecure (remaskChain n 0).toGadget (addEncoding n (BitVec 0)) t := by
  intro _ _ s s'
  rw [Subsingleton.elim s' s]

/-- Every cell must admit a tape for the product experiment to admit a sample. -/
theorem tape_nonempty_iff (N : MNet n k ι κ) :
    Nonempty N.toNetwork.Rand ↔ ∀ C ∈ N.cells, Nonempty C.cell.Rand := by
  constructor
  · induction N with
    | nil => simp
    | snoc N C f ih =>
      rintro ⟨r,s⟩ D hD
      simp only [MNet.cells_snoc, List.mem_append, List.mem_singleton] at hD
      rcases hD with h | rfl
      · exact ih ⟨r⟩ D h
      · exact ⟨s⟩
  · intro h
    apply Network.nonempty_rand
    rw [MNet.cells_toNetwork]
    exact List.forall_mem_map.mpr h

variable (p : MaskedCircuit (wordSignature k) ι κ n n)
  (q : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
  (f : Fin a → κ) (hp : p.WellFormed)

private abbrev select : MaskedCircuit (wordSignature k) ι (Fin a) n n :=
  { p with out := p.out ∘ f }

/-- The old sources and the appended random ports cover the new input type. -/
theorem push_complete (hc : p.Complete) : (Flat.push p q f hp).Complete := by
  have e : (Flat.push p q f hp).src = seqSrc q (select p f) := by
    funext i
    induction i using Fin.addCases <;> simp [Flat.push, seqSrc, select]
  rw [MaskedCircuit.Complete, e]
  exact PINIJoined.seqCircuit_complete q (select p f) (fun i => hp (f i)) hc

/-- Coverage of the new circuit wires needs precisely the random ports of the next cell. -/
theorem wires_surjective_iff :
    Function.Surjective (Flat.wires p q f hp) ↔ ReadsRands q := by
  have eq : Flat.wires p q f hp = seqMap q (select p f) (fun i => hp (f i)) := by
    funext w
    rcases w with (_ | i | j) | (_ | i | j) <;> try rfl
    simp only [Flat.wires, Sum.elim_inr, Option.map_some, Program.appendedWire,
      Flat.feed, seqMap, appWire, seqInp, select, Function.comp_apply]
    cases q.src i with
    | inr _ => rfl
    | inl v =>
      cases (p.out (f v.1) v.2).get (hp _ _) <;> rfl
  rw [eq]
  exact P2.seqMap_surjective_iff q (select p f) (fun i => hp (f i))

end MaskingTest.Review.P3
