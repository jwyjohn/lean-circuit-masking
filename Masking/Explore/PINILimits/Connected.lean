/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.PortCount
public import Masking.Security.MixedPINI.Randomness

/-!
# A common component for the output supports

Suppose every tail coordinate can change alone at the zero input.
If a coloring separates that coordinate from output zero, splice two
tapes along the colors. Only the selected output changes. Decoding
fixes it, which is a contradiction. This forces all the output cones
into one component. Every input share must influence this component.
-/

@[expose] public section

namespace Masking.PINILimits.PortCount

open Cslib.Circuits MixedPINI

variable {n k : ℕ} (c : UnaryCircuit n k)
  {I O : Encoding (n+1) (BitVec k)}

/-- Output on the all-zero sharing as a function of the tape. -/
def y (s : Fin c.randCount → BitVec k) := (c.toGadget (wordInterp k)).output 0 s 0

/-- Each tail position can change on its own, with output zero free to compensate. -/
def Varies :=
  ∀ j : Fin n, ∃ t, y c t j.succ ≠ y c 0 j.succ ∧
    ∀ l : Fin n, l ≠ j → y c t l.succ = y c 0 l.succ

private theorem splice (ho : FixesShare O)
    (hc : Implements (c.toGadget (wordInterp k)) I O fun s => s)
    (h : Varies c)
    (w : Fin (n+1) → Wire c.inputCount c.size) (hw : ∀ j, c.out 0 j = some (w j))
    (a : Source n c.randCount → Prop) [DecidablePred a] (b : Fin (n+1) → Prop)
    (hb : b 0) (he : ∀ j, b j → ∀ i ∈ c.program.wireSupport (w j), a (c.src i))
    (hn : ∀ j, ¬ b j → ∀ i ∈ c.program.wireSupport (w j), ¬ a (c.src i)) :
    ∀ j, b j := by
  have same (u v : Fin c.randCount → BitVec k) (j)
      (hu : ∀ i ∈ c.program.wireSupport (w j), ∀ r, c.src i = .inr r → u r = v r) :
      y c u j = y c v j := by
    simp only [y,Gadget.output_apply,MaskedCircuit.toGadget_out,hw]
    apply Program.trace_congr
    intro i hi
    unfold MaskedCircuit.inputVec
    cases e : c.src i with
    | inl => rfl
    | inr r => exact hu i hi r e
  intro j
  induction j using Fin.cases with
  | zero => exact hb
  | succ j =>
    by_contra hj
    obtain ⟨t,ne,eq⟩ := h j
    let s (r : Fin c.randCount) := if a (.inr r) then (0 : BitVec k) else t r
    have yes (l) (hl : b l) : y c s l = y c 0 l := by
      refine same _ _ l fun i hi r e => ?_
      have ha := he l hl i hi
      rw [e] at ha
      exact ite_eq_left ha
    have no (l) (hl : ¬ b l) : y c s l = y c t l := by
      refine same _ _ l fun i hi r e => ?_
      have ha := hn l hl i hi
      rw [e] at ha
      exact ite_eq_right ha
    have all : y c s = y c 0 := by
      refine ho j.succ _ _ ((hc 0 s 0).trans (hc 0 0 0).symm) ?_
      intro l
      induction l using Fin.cases with
      | zero => exact fun _ => yes 0 hb
      | succ i =>
        intro hi
        by_cases hl : b i.succ
        · exact yes _ hl
        · exact (no _ hl).trans (eq _ fun e => hi (congrArg Fin.succ e))
    exact ne ((no _ hj).symm.trans (congrFun all _))

private theorem all_inputs (hk : 1 ≤ k) (hi : FixesShare I)
    (hc : Implements (c.toGadget (wordInterp k)) I O fun s => s)
    (w : Fin (n+1) → Wire c.inputCount c.size) (hw : ∀ j, c.out 0 j = some (w j))
    (a : Source n c.randCount → Prop)
    (ha : ∀ j, ∀ i ∈ c.program.wireSupport (w j), a (c.src i)) :
    ∀ j, a (.inl (0,j)) := by
  intro j
  by_contra hn
  let x := Function.update (0 : Fin (n+1) → BitVec k) j 1
  have out : (c.toGadget (wordInterp k)).output (fun _ => x) 0 0 = y c 0 := by
    funext l
    simp only [y,Gadget.output_apply,MaskedCircuit.toGadget_out,hw]
    apply Program.trace_congr
    intro i hi
    have hl := ha l i hi
    unfold MaskedCircuit.inputVec
    cases e : c.src i with
    | inr => rfl
    | inl p =>
      obtain ⟨u,v⟩ := p
      rw [e,Subsingleton.elim u 0] at hl
      exact Function.update_of_ne (show v ≠ j from fun he => hn (he ▸ hl)) _ _
  have eq : I.decode x = I.decode 0 :=
    (hc (fun _ => x) 0 0).symm.trans ((congrArg O.decode out).trans (hc 0 0 0))
  have hx : x = 0 := hi j _ _ eq fun i he => Function.update_of_ne he _ _
  have bad := congrFun hx j
  simp only [x,Function.update_self,Pi.zero_apply] at bad
  exact (show (1 : BitVec k) ≠ 0 from fun he => by
    have e := par_xor_one hk (0 : BitVec k)
    rw [he] at e
    simp at e) bad

/-- Connected output supports need one binary gate per input after
the first, plus one per distinct random port in the output cones. -/
theorem connected (hk : 1 ≤ k) (hi : FixesShare I) (ho : FixesShare O)
    (hw : c.WellFormed) (hc : Implements (c.toGadget (wordInterp k)) I O fun s => s)
    (h : Varies c) : n + (live c).card ≤ c.countOps binary := by
  classical
  choose w ew using (fun j => Option.isSome_iff_exists.mp (hw 0 j))
  obtain ⟨rep,code,key⟩ := colors c.program c.src (.inl (0,0))
  let D := (Fin (n+1) → Bool) × (↥(live c) → Bool)
  let paint (p : D) : Source n c.randCount → Bool
    | .inl (_,j) => p.1 j
    | .inr r => if hr : r ∈ live c then p.2 ⟨r,hr⟩ else false
  let label (p : D) := (paint p (rep (w 0)), code (paint p))
  have inj : Function.Injective label := by
    intro p q heq
    have e := congrArg Prod.snd heq
    let a (i) := paint p i = paint q i
    let b (j) := a (rep (w j))
    have both (j) (i) (hi : i ∈ c.program.wireSupport (w j)) : b j ↔ a (c.src i) := by
      exact key _ _ e (w j) i hi
    have hb := splice c ho hc h w ew a b (congrArg Prod.fst heq)
      (fun j hj i hi => (both j i hi).mp hj)
      (fun j hj i hi => mt (both j i hi).mpr hj)
    have ha := fun j i hi => (both j i hi).mp (hb j)
    apply Prod.ext
    · exact funext (all_inputs c hk hi hc w ew a ha)
    · funext r
      obtain ⟨_,j,u,hu,i,hi,hs⟩ := Finset.mem_filter.mp r.property
      rw [ew] at hu
      obtain rfl := Option.some.inj hu
      have e := ha j i hi
      rw [hs] at e
      simpa [a,paint,r.property] using e
  have le := Fintype.card_le_of_injective label inj
  simp only [D,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,← pow_add,← Nat.pow_succ',Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at le
  change n+(live c).card ≤ countOps c.program binary
  omega

end Masking.PINILimits.PortCount
