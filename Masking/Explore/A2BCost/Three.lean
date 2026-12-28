/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Necessary
public import Masking.Explore.A2BCost.Support
import Mathlib.Tactic.FinCases

/-!
# Three gates are necessary from width two

Security lets us match any wire value at any secret. Correctness then forces each output
to attain every value. A first gate that reads both shares violates the matching property.
After exchanging the names of the shares if needed, every wire before the second gate
is either the second share or independent of it.

The XOR of two functions that each use at most one share cannot be the sum.
The remaining case has a binary last gate with one argument equal to the second share.
We vary that share and check the resulting identities on the low two bits. This restriction
only applies to the binary gate. Earlier gates may use arbitrary shifts.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace A2BCost

variable {k m n g : ℕ}

private abbrev Value (k m : ℕ) :=
  BitVec k → BitVec k → (Fin m → BitVec k) → BitVec k

private def Matches (f : Value k m) : Prop :=
  ∀ a b ρ s, ∃ x y σ, x + y = s ∧ f x y σ = f a b ρ

private def Correct (f v : Value k m) : Prop :=
  ∀ a b ρ, f a b ρ ^^^ v a b ρ = a + b

private theorem Correct.symm {f v : Value k m} (h : Correct f v) : Correct v f :=
  fun a b ρ => (BitVec.xor_comm _ _).trans (h a b ρ)

private theorem Correct.range {f v : Value k m} (h : Correct f v) (hf : Matches f)
    (z : BitVec k) : ∃ a b ρ, v a b ρ = z := by
  obtain ⟨a, b, ρ, hs, he⟩ := hf 0 0 0 (f 0 0 0 ^^^ z)
  refine ⟨a, b, ρ, (BitVec.xor_right_inj (f 0 0 0)).mp ?_⟩
  rw [← he, h, hs, he]

private def Fixed (f : Value k m) : Prop := ∀ a b ρ, f a b ρ = f a 0 ρ

private def Single (f : Value k m) : Prop := Fixed f ∨ Fixed (flip f)

private def Raw (f : Value k m) : Prop :=
  f = (fun a _ _ => a) ∨ f = (fun _ b _ => b) ∨ (Fixed f ∧ Fixed (flip f))

private def Old (f : Value k m) : Prop := Fixed f ∨ f = fun _ b _ => b

private theorem Raw.old {f : Value k m} (h : Raw f) : Old f := by
  rcases h with rfl | rfl | h
  · exact .inl fun _ _ _ => rfl
  · exact .inr rfl
  · exact .inl h.1

private theorem Raw.flipOld {f : Value k m} (h : Raw f) : Old (flip f) := by
  rcases h with rfl | rfl | h
  · exact .inr rfl
  · exact .inl fun _ _ _ => rfl
  · exact .inl h.2

private theorem Old.single {f : Value k m} (h : Old f) : Single f := by
  rcases h with h | rfl
  · exact .inl h
  · exact .inr fun _ _ _ => rfl

private theorem Single.rectangle {f : Value k m} (h : Single f) :
    f 1 1 0 ^^^ f 1 0 0 = f 0 1 0 ^^^ f 0 0 0 := by
  rcases h with h | h
  · rw [h 1 1, h 0 1, BitVec.xor_self, BitVec.xor_self]
  · unfold Fixed flip at h
    rw [h 1 1, h 0 1]

private theorem separate (hk : 2 ≤ k) {f v : Value k m} (h : Correct f v)
    (hf : Single f) (hv : Single v) : False := by
  have e : f 1 1 0 ^^^ v 1 1 0 ^^^ (f 1 0 0 ^^^ v 1 0 0) =
      f 0 1 0 ^^^ v 0 1 0 ^^^ (f 0 0 0 ^^^ v 0 0 0) := by
    calc
      _ = (f 1 1 0 ^^^ f 1 0 0) ^^^ (v 1 1 0 ^^^ v 1 0 0) := by ac_rfl
      _ = _ := by rw [hf.rectangle, hv.rectangle]; ac_rfl
  simp only [h _ _ _, add_zero, zero_add] at e
  exact one_add_one_ne_zero_of_two_le hk ((BitVec.xor_left_inj 1).mp (by simpa using e))

-- Both orders of subtraction matter when the second share is an argument.
private inductive Bin where
  | xor | and | or | add | sub | rev

private def Bin.run (o : Bin) (x y : BitVec k) : BitVec k :=
  match o with
  | .xor => x ^^^ y
  | .and => x &&& y
  | .or => x ||| y
  | .add => x + y
  | .sub => x - y
  | .rev => y - x

private def Bin.swap : Bin → Bin
  | .sub => .rev
  | .rev => .sub
  | o => o

private theorem Bin.swap_run (o : Bin) (x y : BitVec k) : o.run x y = o.swap.run y x := by
  cases o <;> simp [run, swap, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm, add_comm]

private theorem Bin.low (hk : 2 ≤ k) (o : Bin) (x y : BitVec k) :
    (o.run x y).setWidth 2 = o.run (x.setWidth 2) (y.setWidth 2) := by
  have sub (a b : BitVec k) :
      (a - b).setWidth 2 = a.setWidth 2 - b.setWidth 2 := by
    rw [eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ hk, sub_add_cancel]
  cases o <;> simp [run, sub, BitVec.setWidth_add _ _ hk]

private theorem lift_low (hk : 2 ≤ k) (b : BitVec 2) : (b.setWidth k).setWidth 2 = b := by
  rw [BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_eq]

-- Some low-bit value of a binary gate on the raw shares is absent at another secret.
private theorem raw_excluded (hk : 2 ≤ k) (o : Bin)
    (h : Matches (m := m) (k := k) (fun a b _ => o.run a b)) : False := by
  have witness : ∃ a b s : BitVec 2, ∀ x y : BitVec 2,
      x + y = s → o.run x y ≠ o.run a b := by
    cases o <;> decide +kernel
  obtain ⟨a, b, s, hw⟩ := witness
  obtain ⟨x, y, _, he, hv⟩ := h (a.setWidth k) (b.setWidth k) 0 (s.setWidth k)
  apply hw (x.setWidth 2) (y.setWidth 2)
  · rw [← BitVec.setWidth_add _ _ hk, he, lift_low hk]
  · simpa only [Bin.low hk, lift_low hk] using congrArg (BitVec.setWidth 2) hv

private def Form (P : Value k m → Prop) (f : Value k m) : Prop :=
  Single f ∨ ∃ (o : Bin) (u : Value k m), P u ∧ Fixed u ∧
    f = fun a b ρ => o.run (u a b ρ) b

private theorem binary {P : Value k m → Prop} (old : ∀ f, P f → Old f)
    (o : Bin) {u v : Value k m} (hu : P u) (hv : P v) :
    Form P (fun a b ρ => o.run (u a b ρ) (v a b ρ)) := by
  rcases old _ hu with h | rfl <;> rcases old _ hv with l | rfl
  · exact .inl (.inl fun a b ρ => congrArg₂ o.run (h a b ρ) (l a b ρ))
  · exact .inr ⟨o, u, hu, h, rfl⟩
  · exact .inr ⟨o.swap, v, hv, l, by funext a b ρ; exact o.swap_run _ _⟩
  · exact .inl (.inr fun _ _ _ => rfl)

private def gate (op : WordOp k) (args : Fin ((wordSignature k).Arity op) → Value k m) :
    Value k m := fun a b ρ => wordInterp k op (fun i => args i a b ρ)

private theorem classify {P : Value k m → Prop} (old : ∀ f, P f → Old f)
    (op : WordOp k) (args : Fin ((wordSignature k).Arity op) → Value k m)
    (ha : ∀ i, P (args i)) : Form P (gate op args) := by
  have unary (u : Value k m) (hu : P u) (g : BitVec k → BitVec k) :
      Form P (fun a b ρ => g (u a b ρ)) := by
    rcases old _ hu with h | rfl
    · exact .inl (.inl fun a b ρ => congrArg g (h a b ρ))
    · exact .inl (.inr fun _ _ _ => rfl)
  cases op with
  | const _ => exact .inl (.inl fun _ _ _ => rfl)
  | not => exact unary _ (ha 0) (~~~·)
  | neg => exact unary _ (ha 0) (-·)
  | shl j => exact unary _ (ha 0) (· <<< j)
  | shr j => exact unary _ (ha 0) (· >>> j)
  | xor => exact binary old .xor (ha 0) (ha 1)
  | and => exact binary old .and (ha 0) (ha 1)
  | or => exact binary old .or (ha 0) (ha 1)
  | add => exact binary old .add (ha 0) (ha 1)
  | sub => exact binary old .sub (ha 0) (ha 1)

private theorem first_single (hk : 2 ≤ k) (op : WordOp k)
    (args : Fin ((wordSignature k).Arity op) → Value k m) (ha : ∀ i, Raw (args i))
    (hs : Matches (gate op args)) : Single (gate op args) := by
  rcases classify (fun _ => Raw.old) op args ha with h | ⟨o, u, hu, _, e⟩
  · exact h
  rw [e] at hs ⊢
  rcases hu with rfl | rfl | hu
  · exact (raw_excluded hk o hs).elim
  · exact .inr fun _ _ _ => rfl
  · exact .inr fun a b ρ => congrArg (fun y => o.run y a) (hu.2 a b ρ)

-- At fixed a and coins, an earlier output is either constant in b or equal to b.
private theorem no_binary_last (hk : 2 ≤ k) (o : Bin) {u v : Value k m}
    (hu : Fixed u) (hv : Old v)
    (h : Correct (fun a b ρ => o.run (u a b ρ) b) v)
    (hs : Matches (fun a b ρ => o.run (u a b ρ) b)) : False := by
  have low (a : BitVec k) (ρ : Fin m → BitVec k) (b : BitVec 2) :
      o.run ((u a 0 ρ).setWidth 2) b ^^^ (v a (b.setWidth k) ρ).setWidth 2 =
        a.setWidth 2 + b := by
    have e := congrArg (BitVec.setWidth 2) (h a (b.setWidth k) ρ)
    dsimp only at e
    rw [hu a (b.setWidth k), BitVec.setWidth_xor, Bin.low hk, BitVec.setWidth_add _ _ hk,
      lift_low hk] at e
    exact e
  rcases hv with hv | rfl
  · have block :
        (∃ a : BitVec 2, ∀ x z : BitVec 2, ¬ ∀ b, o.run x b ^^^ z = a + b) ∨
        (∃ z : BitVec 2, ∀ a x : BitVec 2, ¬ ∀ b, o.run x b ^^^ z = a + b) := by
      cases o <;> decide +kernel
    rcases block with ⟨a, ha⟩ | ⟨z, hz⟩
    · apply ha ((u (a.setWidth k) 0 0).setWidth 2) ((v (a.setWidth k) 0 0).setWidth 2)
      intro b
      simpa only [hv (a.setWidth k) (b.setWidth k), lift_low hk] using low (a.setWidth k) 0 b
    · obtain ⟨a, b, ρ, he⟩ := h.range hs (z.setWidth k)
      rw [hv] at he
      apply hz (a.setWidth 2) ((u a 0 ρ).setWidth 2)
      intro y
      simpa only [hv a (y.setWidth k), he, lift_low hk] using low a ρ y
  · have block : ∀ x : BitVec 2, ¬ ∀ b, o.run x b ^^^ b = 1 + b := by
      cases o <;> decide +kernel
    apply block ((u ((1 : BitVec 2).setWidth k) 0 0).setWidth 2)
    intro b
    simpa only [lift_low hk] using low ((1 : BitVec 2).setWidth k) 0 b

private theorem last_old (hk : 2 ≤ k) {f v : Value k m} (hf : Form Old f)
    (hv : Old v) (h : Correct f v) (hs : Matches f) : False := by
  rcases hf with hf | ⟨o, u, _, hu, rfl⟩
  · exact separate hk h hf hv.single
  · exact no_binary_last hk o hu hv h hs

private theorem last_gate (hk : 2 ≤ k) {f v : Value k m} (h : Correct f v)
    (op : WordOp k) (args : Fin ((wordSignature k).Arity op) → Value k m)
    (ha : ∀ i, Old (args i)) (hs : Matches (gate op args))
    (hf : Old f ∨ f = gate op args) (hv : Old v ∨ v = gate op args) : False := by
  have form := classify (P := Old) (fun _ h => h) op args ha
  rcases hf with hf | rfl <;> rcases hv with hv | rfl
  · exact separate hk h hf.single hv.single
  · exact last_old hk form hf h.symm hs
  · exact last_old hk form hv h hs
  · exact one_add_one_ne_zero_of_two_le hk ((h 1 1 0).symm.trans BitVec.xor_self)

private def wire (p : Program (wordSignature k) n g) (z : Fin n → Value k m)
    (w : Wire n g) : Value k m :=
  fun a b ρ => p.trace (wordInterp k) (fun i => z i a b ρ) w

private theorem prior (p : Program (wordSignature k) n g) (l : Line (wordSignature k) n g)
    (z : Fin n → Value k m) (w : Wire n g) :
    wire (p.gate l) z w.castSucc = wire p z w := by
  funext a b ρ
  exact Program.trace_gate_castSucc _ _ _ _ _

private theorem newest (p : Program (wordSignature k) n g) (l : Line (wordSignature k) n g)
    (z : Fin n → Value k m) :
    wire (p.gate l) z (.gate (Fin.last g)) = gate l.op (fun i => wire p z (l.wires i)) := by
  funext a b ρ
  exact Program.eval_gate_last _ _ _ _

private theorem decompose (p : Program (wordSignature k) n g) (l : Line (wordSignature k) n g)
    (z : Fin n → Value k m) (w : Wire n (g + 1)) :
    (∃ u, wire (p.gate l) z w = wire p z u) ∨
      wire (p.gate l) z w = gate l.op (fun i => wire p z (l.wires i)) := by
  cases w with
  | input i => exact .inl ⟨.input i, rfl⟩
  | gate j =>
    induction j using Fin.lastCases with
    | last => exact .inr (newest _ _ _)
    | cast i => exact .inl ⟨.gate i, prior _ _ _ (.gate i)⟩

private theorem orient (hk : 2 ≤ k) (p : Program (wordSignature k) n g) (hg : g ≤ 1)
    (z : Fin n → Value k m) (hz : ∀ i, Raw (z i)) (hs : ∀ w, Matches (wire p z w)) :
    (∀ w, Old (wire p z w)) ∨ (∀ w, Old (flip (wire p z w))) := by
  cases p with
  | empty =>
    left
    rintro (i | j)
    · exact (hz i).old
    · exact j.elim0
  | @gate g p l =>
    have h : g = 0 := by omega
    subst g
    have hr : ∀ w, Raw (wire p z w) := by
      rintro (i | j)
      · exact hz i
      · exact j.elim0
    have hl := hs (.gate (Fin.last 0))
    rw [newest] at hl
    rcases first_single hk l.op _ (fun i => hr (l.wires i)) hl with h | h
    · left
      intro w
      rcases decompose p l z w with ⟨u, e⟩ | e
      · rw [e]; exact (hr u).old
      · rw [e]; exact .inl h
    · right
      intro w
      rcases decompose p l z w with ⟨u, e⟩ | e
      · rw [e]; exact (hr u).flipOld
      · rw [e]; exact .inl h

private theorem too_short (hk : 2 ≤ k) (p : Program (wordSignature k) n g) (hg : g ≤ 2)
    (z : Fin n → Value k m) (hz : ∀ i, Raw (z i)) (hs : ∀ w, Matches (wire p z w))
    (w v : Wire n g) (h : Correct (wire p z w) (wire p z v)) : False := by
  cases p with
  | empty =>
    have ho : ∀ i, Single (wire (.empty : Program (wordSignature k) n 0) z i) := by
      rintro (i | j)
      · exact (hz i).old.single
      · exact j.elim0
    exact separate hk h (ho w) (ho v)
  | @gate g p l =>
    have prev (u : Wire n g) : Matches (wire p z u) := by
      rw [← prior p l z u]
      exact hs _
    have hl := hs (.gate (Fin.last g))
    rw [newest] at hl
    rcases orient hk p (by omega) z hz prev with ho | ho
    · have incl (u : Wire n (g + 1)) : Old (wire (p.gate l) z u) ∨
          wire (p.gate l) z u = gate l.op (fun i => wire p z (l.wires i)) := by
        apply (decompose p l z u).imp_left
        rintro ⟨j, e⟩
        rw [e]
        exact ho _
      exact last_gate hk h l.op _ (fun i => ho (l.wires i)) hl (incl w) (incl v)
    · have incl (u : Wire n (g + 1)) : Old (flip (wire (p.gate l) z u)) ∨
          flip (wire (p.gate l) z u) = gate l.op (fun i => flip (wire p z (l.wires i))) := by
        rcases decompose p l z u with ⟨j, e⟩ | e
        · rw [e]; exact .inl (ho _)
        · rw [e]; exact .inr rfl
      have h' : Correct (flip (wire (p.gate l) z w)) (flip (wire (p.gate l) z v)) :=
        fun a b ρ => (h b a ρ).trans (add_comm _ _)
      refine last_gate hk h' l.op _ (fun i => ho (l.wires i)) ?_ (incl w) (incl v)
      intro a b ρ s
      obtain ⟨x, y, σ, he, hv⟩ := hl b a ρ s
      exact ⟨y, x, σ, (add_comm _ _).trans he, hv⟩

private def sources (c : A2BCircuit k) (i : Fin c.inputCount) : Value k c.randCount :=
  fun a b ρ => c.inputVec (fun _ => ![a, b]) ρ i

private theorem raw_sources (c : A2BCircuit k) (i : Fin c.inputCount) : Raw (sources c i) := by
  unfold sources MaskedCircuit.inputVec
  cases c.src i with
  | inl p =>
    obtain ⟨j, l⟩ := p
    fin_cases l
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | inr => exact .inr (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)

private theorem matches_wire {c : A2BCircuit k} (hc : IsSecureA2B c)
    (w : Wire c.inputCount c.size) : Matches (wire c.program (sources c) w) := by
  intro a b ρ s
  let enc := addEncoding 2 (BitVec k)
  let sample (x y : BitVec k) (σ : Fin c.randCount → BitVec k) :
      ((i : Fin 1) → enc.Sharing (x + y)) × (Fin c.randCount → BitVec k) :=
    (fun _ => ⟨![x, y], by simp [enc, addEncoding, Fin.sum_univ_two]⟩, σ)
  have : Nonempty (((_ : Fin 1) → enc.Sharing s) × (Fin c.randCount → BitVec k)) :=
    ⟨(fun _ => ⟨![s, 0], by simp [enc, addEncoding, Fin.sum_univ_two]⟩, 0)⟩
  have hs := hc.2.2 {some w} (by simp) (fun _ => a + b) (fun _ => s)
  obtain ⟨p, hp⟩ := SameDist.exists_eq hs (sample a b ρ)
  have hw := congrFun hp ⟨some w, Finset.mem_singleton_self _⟩
  simp only [Gadget.obs_apply] at hw
  refine ⟨(p.1 0).1 0, (p.1 0).1 1, p.2, ?_, ?_⟩
  · simpa [addEncoding, Fin.sum_univ_two] using (p.1 0).2
  · have he : (fun i => (p.1 i).1) = fun _ => ![(p.1 0).1 0, (p.1 0).1 1] := by
      funext i j
      rw [Subsingleton.elim i 0]
      fin_cases j <;> rfl
    rw [he] at hw
    exact hw

/-! ### Input sources of the two outputs -/

private abbrev deps (c : A2BCircuit k) (w : Wire c.inputCount c.size) :=
  (c.program.wireSupport w).image c.src

private abbrev valueAt (c : A2BCircuit k) (w : Wire c.inputCount c.size) :=
  wire c.program (sources c) w

private theorem both_shares {c : A2BCircuit k} {w : Wire c.inputCount c.size}
    (hw : ¬ Single (valueAt c w)) (j : Fin 2) :
    Sum.inl (0, j) ∈ deps c w := by
  by_contra hn
  have ha (i) (hi : i ∈ c.program.wireSupport w) : c.src i ≠ .inl (0, j) :=
    fun e => hn (Finset.mem_image.mpr ⟨i, hi, e⟩)
  apply hw
  fin_cases j
  · right
    intro a b ρ
    apply c.program.trace_congr
    intro i hi
    have e := ha i hi
    simp only [sources, MaskedCircuit.inputVec]
    cases h : c.src i with
    | inr => rfl
    | inl p =>
      obtain ⟨l, j⟩ := p
      rw [Subsingleton.elim l 0] at h
      fin_cases j
      · exact (e h).elim
      · rfl
  · left
    intro a b ρ
    apply c.program.trace_congr
    intro i hi
    have e := ha i hi
    simp only [sources, MaskedCircuit.inputVec]
    cases h : c.src i with
    | inr => rfl
    | inl p =>
      obtain ⟨l, j⟩ := p
      rw [Subsingleton.elim l 0] at h
      fin_cases j
      · rfl
      · exact (e h).elim

private theorem overlap (hk : 2 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c)
    {w v : Wire c.inputCount c.size} (h : Correct (valueAt c w) (valueAt c v))
    (hw : ¬ Single (valueAt c w)) : ∃ x ∈ deps c w, x ∈ deps c v := by
  by_contra! disj
  have const (a b : BitVec k) (ρ : Fin c.randCount → BitVec k) :
      valueAt c v a b ρ = valueAt c v 0 0 0 := by
    let σ (i : Fin c.randCount) := if Sum.inr i ∈ deps c w then ρ i else 0
    have ew : valueAt c w a b σ = valueAt c w a b ρ := by
      apply c.program.trace_congr
      intro i hi
      have hi' : c.src i ∈ deps c w := Finset.mem_image_of_mem _ hi
      simp only [sources, MaskedCircuit.inputVec]
      cases e : c.src i with
      | inl => rfl
      | inr q =>
        rw [e] at hi'
        exact ite_eq_left hi'
    have ev : valueAt c v a b σ = valueAt c v 0 0 0 := by
      apply c.program.trace_congr
      intro i hi
      have hi' : c.src i ∉ deps c w :=
        fun hi' => disj _ hi' (Finset.mem_image_of_mem _ hi)
      simp only [sources, MaskedCircuit.inputVec]
      cases e : c.src i with
      | inl p =>
        obtain ⟨l, j⟩ := p
        rw [e, Subsingleton.elim l 0] at hi'
        exact (hi' (both_shares hw _)).elim
      | inr q =>
        rw [e] at hi'
        exact ite_eq_right hi'
    have e := h a b σ
    rw [ew, ev] at e
    exact (BitVec.xor_right_inj _).mp ((h a b ρ).trans e.symm)
  have all (z : BitVec k) : z = valueAt c v 0 0 0 := by
    obtain ⟨a, b, ρ, e⟩ := h.range (matches_wire hc w) z
    exact e.symm.trans (const a b ρ)
  exact one_add_one_ne_zero_of_two_le hk ((all _).trans (all 0).symm)

/-- The supports of the output wires contain both shares and at most `size + 1` distinct
sources in total. The supports count aliases of the same source once. -/
theorem output_sources (hk : 2 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c)
    {w v : Wire c.inputCount c.size} (hw : c.out 0 0 = some w) (hv : c.out 0 1 = some v) :
    let S := (c.program.wireSupport w).image c.src ∪ (c.program.wireSupport v).image c.src
    S.card ≤ c.size + 1 ∧ ∀ j, Sum.inl (0, j) ∈ S := by
  have h : Correct (valueAt c w) (valueAt c v) := by
    intro a b ρ
    have e := A2BCircuit.out_xor_out hc.2.1 (fun _ => ![a, b]) ρ
    rw [hw, hv] at e
    exact e
  by_cases he : Single (valueAt c w)
  · have hm : ¬ Single (valueAt c v) := separate hk h he
    obtain ⟨x, hx, hy⟩ := overlap hk hc h.symm hm
    exact ⟨card_union_support_le c.program c.src w v x hy hx,
      fun j => Finset.mem_union_right _ (both_shares hm j)⟩
  · obtain ⟨x, hx, hy⟩ := overlap hk hc h he
    exact ⟨card_union_support_le c.program c.src w v x hx hy,
      fun j => Finset.mem_union_left _ (both_shares he j)⟩

end A2BCost

open A2BCost

/-- Any secure conversion on words of at least two bits needs at least three gates.
The input layout and the number of random words are arbitrary. -/
theorem three_le_size_of_isSecureA2B {k : ℕ} (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsSecureA2B c) : 3 ≤ c.size := by
  by_contra h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc.1 0 0)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc.1 0 1)
  refine too_short hk c.program (by omega) (sources c) (raw_sources c) (matches_wire hc) w v ?_
  intro a b ρ
  have e := A2BCircuit.out_xor_out hc.2.1 (fun _ => ![a, b]) ρ
  rw [hw, hv] at e
  exact e

/-- The minimum cost of a first-order secure A2B is at least three for every `k ≥ 2`. -/
theorem three_le_a2bGateComplexity {k : ℕ} (hk : 2 ≤ k) : 3 ≤ a2bGateComplexity k := by
  apply le_minCost_iff.mpr
  intro c hc
  exact_mod_cast three_le_size_of_isSecureA2B hk hc

end Masking
