/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.MaskProof
public import Masking.Explore.PINIConv.LogA2B

/-!
# Reduction from word circuits to a finite continuation test

Supply a list of three-bit functions at the start. Every gate that already
has one of these functions on its low three bits can be omitted. The other
gates give a path in the finite model. The order of the omitted gates and
the output positions are arbitrary.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits

variable {k n g : ℕ}

/-- Mark the operations outside binary XOR, addition and subtraction. -/
def outsideBinary : WordOp k → Bool
  | .xor | .add | .sub => false
  | _ => true

namespace Lanes

open TwoBits

/-- Two shares and a single tape value at the original width. -/
abbrev WireFn (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k

/-- The low three bits depend only on the corresponding bits of the ports. -/
def Matches (f : WireFn k) (z : Fn) :=
  ∀ u v w, (f u v w).setWidth 3 = z (u.setWidth 3, v.setWidth 3, w.setWidth 3)

/-- On the zero input a probe can keep its value under one of two input changes. -/
def Move (f : WireFn k) :=
  ∃ t, f 1 0 t = f 0 0 0 ∨ f 0 1 t = f 0 0 0

/-- Wire functions for the standard sources. -/
def sources : List Fn := [fun s => s.1, fun s => s.2.1, fun s => s.2.2]

/-- A program trace interpreted on the two shares and tape. -/
def trace (p : Program (wordSignature k) n g) (X : Fin n → WireFn k) (w : Wire n g) :
    WireFn k := fun u v t => p.trace (wordInterp k) (fun j => X j u v t) w

private def Free (l : List Fn) (f : WireFn k) := ∃ z ∈ l, Matches f z

private noncomputable def saved (l : List Fn) (f : WireFn k) : ℕ := by
  classical
  exact if Free l f then 1 else 0

private theorem keep (l : List Fn) (f : WireFn k) (h : Free l f) : saved l f = 1 := by
  classical
  simp [saved, h]

private theorem Path.subset {l q : List Fn} (h : Path n l q) : l ⊆ q := by
  induction h with
  | nil => exact fun _ hx => hx
  | cons _ _ ih => exact fun _ hx => ih (List.mem_cons_of_mem _ hx)

private theorem Move.good (hk : 3 ≤ k) {f : WireFn k} {z : Fn}
    (h : Move f) (h₀ : f 0 0 0 = 0) (hz : Matches f z) : Good z := by
  obtain ⟨t, ht⟩ := h
  have e₁ : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  have e₀ : (0 : BitVec k).setWidth 3 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  refine ⟨t.setWidth 3, ?_⟩
  rcases ht with ht | ht
  · left
    simpa only [ht, h₀, e₀, e₁] using (hz 1 0 t).symm
  · right
    simpa only [ht, h₀, e₀, e₁] using (hz 0 1 t).symm

private def Has (l : List Fn) (f : WireFn k) :=
  f 0 0 0 = 0 ∧ ∃ z ∈ l, Matches f z ∧ Good z

private theorem gate_low (hk : 3 ≤ k) (o : WordOp k) (ho : outsideBinary o = false)
    (A : Fin ((wordSignature k).Arity o) → WireFn k)
    {l : List Fn} (h : ∀ i, Has l (A i))
    (hm : Move (fun u v t => wordInterp k o (fun i => A i u v t))) :
    let f := fun u v t => wordInterp k o (fun i => A i u v t)
    f 0 0 0 = 0 ∧ ∃ z, Matches f z ∧ Next l z := by
  cases o <;> simp only [outsideBinary, Bool.true_eq_false] at ho
  all_goals
    obtain ⟨h₀,x,hx,ex,sx⟩ := h 0
    obtain ⟨h₁,y,hy,ey,sy⟩ := h 1
  · have hz : A 0 0 0 0 ^^^ A 1 0 0 0 = 0 := by rw [h₀,h₁]; exact BitVec.xor_self
    have e : Matches (fun u v t => A 0 u v t ^^^ A 1 u v t) (op 0 x y) := by
      intro u v t
      simp [op, ex u v t, ey u v t]
    exact ⟨hz, _, e, Move.good hk hm hz e, 0,x,y,hx,hy,sx,sy,rfl⟩
  · have hz : A 0 0 0 0 + A 1 0 0 0 = 0 := by rw [h₀,h₁,add_zero]
    have e : Matches (fun u v t => A 0 u v t + A 1 u v t) (op 1 x y) := by
      intro u v t
      rw [BitVec.setWidth_add _ _ hk, ex, ey]
      rfl
    exact ⟨hz, _, e, Move.good hk hm hz e, 1,x,y,hx,hy,sx,sy,rfl⟩
  · have hz : A 0 0 0 0 - A 1 0 0 0 = 0 := by rw [h₀,h₁,sub_zero]
    have e : Matches (fun u v t => A 0 u v t - A 1 u v t) (op 2 x y) := by
      intro u v t
      change (TwoBits.run 4 _ _).setWidth 3 = _
      rw [ThreeBits.run_low hk, ex, ey]
      rfl
    exact ⟨hz, _, e, Move.good hk hm hz e, 2,x,y,hx,hy,sx,sy,rfl⟩

private theorem reduction (hk : 3 ≤ k) (l : List Fn)
    (p : Program (wordSignature k) n g) (X : Fin n → WireFn k)
    (hx : ∀ i, Has l (X i)) (hb : countOps p outsideBinary = 0)
    (hs : ∀ w, Move (trace p X w)) :
    ∃ m q, Path m l q ∧ m + (∑ i, saved l (trace p X (.gate i))) = g ∧
      ∀ w, Has q (trace p X w) := by
  classical
  induction p with
  | empty =>
    refine ⟨0,l,.nil l, by simp, ?_⟩
    rintro (i | j)
    · exact hx i
    · exact j.elim0
  | @gate g p o ih =>
    rw [countOps_gate] at hb
    have ho : outsideBinary o.op = false := by
      cases he : outsideBinary o.op <;> simp [he] at hb ⊢
    have prior (w : Wire n g) : trace (p.gate o) X w.castSucc = trace p X w := by
      funext u v t
      exact Program.trace_gate_castSucc _ _ _ _ _
    obtain ⟨m,q,hq,hm,hw⟩ := ih (by omega) fun w => (prior w) ▸ hs w.castSucc
    let f := trace (p.gate o) X (.gate (Fin.last g))
    have last : f = fun u v t => wordInterp k o.op (fun j => trace p X (o.wires j) u v t) := by
      funext u v t
      exact Program.eval_gate_last _ _ _ _
    obtain ⟨hf,z,hz,hn⟩ : f 0 0 0 = 0 ∧ ∃ z, Matches f z ∧ Next q z := by
      rw [last]
      exact gate_low hk o.op ho _ (fun i => hw (o.wires i)) (last ▸ hs _)
    have cost : (∑ i, saved l (trace (p.gate o) X (.gate i))) =
        (∑ i, saved l (trace p X (.gate i))) + saved l f := by
      rw [Fin.sum_univ_castSucc]
      exact congrArg (· + saved l f) (Finset.sum_congr rfl fun i _ =>
        congrArg (saved l) (prior (.gate i)))
    rw [cost]
    by_cases he : Free l f
    · refine ⟨m,q,hq,by rw [keep _ _ he]; omega,fun w => ?_⟩
      induction w using Wire.lastCases with
      | castSucc w => rw [prior]; exact hw w
      | last =>
        obtain ⟨u,hu,eu⟩ := he
        exact ⟨hf, u, hq.subset hu, eu, Move.good hk (hs _) hf eu⟩
    · refine ⟨m+1, z::q, hq.push hn, ?_,fun w => ?_⟩
      · rw [show saved l f = 0 by simp [saved,he]]
        omega
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [prior]
        obtain ⟨e,u,hu,h⟩ := hw w
        exact ⟨e,u,List.mem_cons_of_mem _ hu,h⟩
      | last => exact ⟨hf,z,List.mem_cons_self, hz, hn.1⟩

private theorem pad {m t : ℕ} {l q : List Fn} (hp : Path m l q) (h : m ≤ t)
    {z : Fn} (hz : z ∈ q) (hg : Good z) : ∃ s, Path t l s ∧ q ⊆ s := by
  induction h with
  | refl => exact ⟨q,hp,fun _ hx => hx⟩
  | step _ ih =>
    obtain ⟨s,hs,hi⟩ := ih
    have hn : Next s (op 0 z z) :=
      ⟨⟨0,.inl BitVec.xor_self⟩,0,z,z,hi hz,hi hz,hg,hg,rfl⟩
    exact ⟨_, hs.push hn, fun _ hx => List.mem_cons_of_mem _ (hi hx)⟩

/-- Supply a single word to all the random ports of a circuit. -/
def input (c : A2BCircuit k) (i : Fin c.inputCount) : WireFn k :=
  fun u v t => c.inputVec (fun _ => ![u,v]) (fun _ => t) i

private theorem raw (c : A2BCircuit k) (l : List Fn) (hl : sources ⊆ l)
    (i : Fin c.inputCount) : Has l (input c i) := by
  unfold input MaskedCircuit.inputVec
  cases c.src i with
  | inl p =>
    obtain ⟨_,j⟩ := p
    fin_cases j
    · exact ⟨rfl, fun s => s.1, hl (by simp [sources]), fun _ _ _ => rfl, 0,.inr rfl⟩
    · exact ⟨rfl, fun s => s.2.1, hl (by simp [sources]), fun _ _ _ => rfl, 0,.inl rfl⟩
  | inr j =>
    exact ⟨rfl, fun s => s.2.2, hl (by simp [sources]), fun _ _ _ => rfl, 0,.inl rfl⟩

private theorem moves (c : A2BCircuit k) (hr : c.randCount = 1)
    (hs : IsPINI (c.toGadget (wordInterp k)) 1) (w : Wire c.inputCount c.size) :
    Move (trace c.program (input c) w) := by
  obtain ⟨S,hS,h⟩ := ((isPINI_one_iff_wire _).mp hs).1 (some w)
  let i : Fin c.randCount := ⟨0,by omega⟩
  have he (t : Fin c.randCount → BitVec k) : t = (fun _ => t i) := by
    funext j
    rw [show j = i by omega]
  let x (u v : BitVec k) := fun _ : Fin 1 => ![u,v]
  by_cases h₀ : (0 : Fin 2) ∈ S
  · obtain ⟨e,ee⟩ := (h (x 0 0) (x 0 1) (by
      intro _ j hj
      rw [Finset.card_le_one.mp hS _ hj _ h₀]
      rfl)).exists_equiv
    have q := ee 0
    rw [he (e 0)] at q
    exact ⟨_, .inr q⟩
  · obtain ⟨e,ee⟩ := (h (x 0 0) (x 1 0) (by
      intro _ j hj
      fin_cases j
      · exact (h₀ hj).elim
      · rfl)).exists_equiv
    have q := ee 0
    rw [he (e 0)] at q
    exact ⟨_, .inl q⟩

/-- The projected wire pool contains only the three raw ports and two XOR masks. -/
def masks : List Fn :=
  sources ++ [fun s => s.1 ^^^ s.2.2, fun s => s.2.1 ^^^ s.2.2]

/-- Projected masks have the codes used in the continuation test. -/
theorem masks_map : masks.map code = start := by
  simp [masks, sources, code_xor, start, a, b, r]

/-- The absence of a correct path forces a lower bound on program size.
Each listed gate already has a function in the supplied pool. -/
theorem size_of_no_path (hk : 3 ≤ k) (d : Bool) (l : List Fn) (hl : sources ⊆ l)
    (ht : ∀ {q f g}, Path n l q → f ∈ q → g ∈ q → Good f → Good g → Pair d f g → False)
    (c : A2BCircuit k)
    (hw : c.WellFormed) (hr : c.randCount = 1) (hb : c.countOps outsideBinary = 0)
    (hc : ∀ x t, join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join (!d) (x 0 0) (x 0 1))
    (hs : IsPINI (c.toGadget (wordInterp k)) 1)
    (S : Finset (Fin c.size))
    (hS : ∀ i ∈ S, ∃ z ∈ l, Matches (trace c.program (input c) (.gate i)) z) :
    n + 1 + S.card ≤ c.size := by
  obtain ⟨m,q,hq,hm,h⟩ := reduction hk l c.program (input c) (raw c l hl) hb (moves c hr hs)
  have ct : S.card ≤ ∑ i, saved l (trace c.program (input c) (.gate i)) := by
    calc
      _ = ∑ _i ∈ S, 1 := by simp
      _ = ∑ i ∈ S, saved l (trace c.program (input c) (.gate i)) :=
        Finset.sum_congr rfl fun i hi => (keep _ _ (hS i hi)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  by_contra hn
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (hw 0 0)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hw 0 1)
  obtain ⟨_,f,hf,ef,sf⟩ := h u
  obtain ⟨_,g,hg,eg,sg⟩ := h v
  obtain ⟨s,hp,hi⟩ := pad hq (show m ≤ n by omega) hf sf
  apply ht hp (hi hf) (hi hg) sf sg
  rintro ⟨x,y,t⟩
  have he := hc (fun _ => ![x.setWidth k,y.setWidth k]) (fun _ => t.setWidth k)
  simp only [Gadget.output_apply, MaskedCircuit.toGadget_out, hu, hv] at he
  have e := congrArg (BitVec.setWidth 3) he
  rw [ThreeBits.join_low hk, ThreeBits.join_low hk] at e
  change join d ((trace c.program (input c) u (x.setWidth k) (y.setWidth k)
    (t.setWidth k)).setWidth 3) ((trace c.program (input c) v (x.setWidth k)
    (y.setWidth k) (t.setWidth k)).setWidth 3) =
    join (!d) ((x.setWidth k).setWidth 3) ((y.setWidth k).setWidth 3) at e
  rw [ef, eg, ThreeBits.lift_low hk, ThreeBits.lift_low hk, ThreeBits.lift_low hk] at e
  exact e

/-- In the one-word XOR, addition and subtraction basis, a well-formed
correct two-share 1-PINI conversion with a checked initial pool needs
at least three more charged gates than the number of initial search levels.
Each listed gate already has a function in the initial pool. -/
theorem size_bound (hk : 3 ≤ k) (d : Bool) (l : List Fn) (hl : sources ⊆ l)
    (ht : checkMore d n (l.map code) = true) (c : A2BCircuit k)
    (hw : c.WellFormed) (hr : c.randCount = 1) (hb : c.countOps outsideBinary = 0)
    (hc : ∀ x t, join d ((c.toGadget (wordInterp k)).output x t 0 0)
      ((c.toGadget (wordInterp k)).output x t 0 1) = join (!d) (x 0 0) (x 0 1))
    (hs : IsPINI (c.toGadget (wordInterp k)) 1)
    (S : Finset (Fin c.size))
    (hS : ∀ i ∈ S, ∃ z ∈ l, Matches (trace c.program (input c) (.gate i)) z) :
    n + 3 + S.card ≤ c.size :=
  size_of_no_path (n := n+2) hk d l hl (fun hp => exclude ht hp) c hw hr hb hc hs S hS

end Lanes
end Masking.PINILimits
