/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.PrefixTape
public import Masking.Explore.PINILimits.PortCount

/-!
# Gates for jointly protected prefix sums

Fix every random word outside the support of the gates to zero. A
gate keeps its value. A port fixed this way gives the same constant
on both sides of any support match. Thus the prefix tape bound applies
to a sample space with at most two words per gate.
-/

@[expose] public section

namespace Masking.PINILimits.PrefixTape

open Cslib.Circuits Joint

variable {n k : ℕ} (c : UnaryCircuit n k)

private theorem reads :
    ∃ R : Finset (Fin c.randCount), R.card ≤ 2*c.size ∧
      ∀ j, ∀ i ∈ c.program.wireSupport (.gate j), ∀ r, c.src i = .inr r → r ∈ R := by
  obtain ⟨S,hs,hi⟩ := PortCount.fanIn c.program
  let R := Finset.univ.filter fun r : Fin c.randCount => Sum.inr r ∈ S.image c.src
  have h : R.image (Sum.inr : Fin c.randCount → PortCount.Source n c.randCount) ⊆
      S.image c.src := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hr).2
  refine ⟨R,?_,fun j i he r e => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨i,hi j he,e⟩⟩⟩
  have le := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Sum.inr_injective] at le
  exact le.trans (Finset.card_image_le.trans hs)

/-- All circuits storing the jointly protected prefixes need quadratically
many gates. The declared tape can have arbitrary unused ports. -/
theorem gates (hk : 2 ≤ k) (h : StoresPrefixes (c.toGadget (wordInterp k))) :
    n*(n+1)/2 - n*(n+1)/2/k ≤ 2*c.size ∧ n*(n+1) ≤ 8*c.size := by
  obtain ⟨R,hr,hu⟩ := reads c
  let lift (s : ↥R → BitVec k) (i : Fin c.randCount) := if hi : i ∈ R then s ⟨i,hi⟩ else 0
  let cut (t : Fin c.randCount → BitVec k) (i : ↥R) := t i
  let G := c.toGadget (wordInterp k)
  have same (w) (x y) (s t : Fin c.randCount → BitVec k)
      (he : G.wire w x s = G.wire w y t) :
      G.wire w x (lift (cut s)) = G.wire w y (lift (cut t)) := by
    cases w with
    | none => rfl
    | some w =>
      cases w with
      | input i =>
        change c.inputVec x _ i = c.inputVec y _ i at he ⊢
        unfold MaskedCircuit.inputVec at he ⊢
        cases h : c.src i with
        | inl p => rw [h] at he; exact he
        | inr r =>
          rw [h] at he
          change s r = t r at he
          simp [lift,cut,he]
      | gate j =>
        have gate (z) (r : Fin c.randCount → BitVec k) :
            G.wire (some (.gate j)) z (lift (cut r)) = G.wire (some (.gate j)) z r := by
          simp only [G,MaskedCircuit.toGadget_wire_some]
          apply Program.trace_congr
          intro i hi
          unfold MaskedCircuit.inputVec
          cases e : c.src i with
          | inl => rfl
          | inr a => exact dite_eq_left (hu j i hi a e)
        rw [gate,gate,he]
  obtain ⟨w,_,hm,hc⟩ := h
  let Y := fun (x : Fin (n+1) → BitVec k) (s : ↥R → BitVec k) i j =>
    G.wire (w i j) (fun _ => x) (lift s)
  have match' : Matches Y := by
    intro i x y hxy s
    obtain ⟨t,ht⟩ := hm i x y hxy (lift s)
    refine ⟨cut t,fun l hl => funext fun j => ?_⟩
    have e := same (w l j) (fun _ => y) (fun _ => x) t (lift s) (congrFun (ht l hl) j)
    have hcs : cut (lift s) = s := funext fun i => dite_eq_left i.property
    rw [hcs] at e
    exact e
  have le := card Y match' (fun x s j => hc x (lift s) j)
  rw [Fintype.card_fun,card_word,Fintype.card_coe,← pow_mul,← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at le
  have lower := (word_rounding (by omega) _ _).mp le
  have div : n*(n+1)/2/k ≤ n*(n+1)/2/2 := Nat.div_le_div_left hk (by decide)
  have ev : 2 ∣ n*(n+1) := by
    rcases Nat.even_or_odd n with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
  obtain ⟨d,hd⟩ := ev
  omega

end Masking.PINILimits.PrefixTape
