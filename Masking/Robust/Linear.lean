/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Linear
public import Masking.Robust.Circuit

/-!
# Share-wise gadgets with glitches

A share-wise gadget is glitch-robust PINI for each order, for each number of shares, and for each
set of registers: a glitch in the logic of one share index does not go to a different share index.

## Main statements

* `Masking.xorGadget_isRobustPINI`: the share-wise XOR.
* `Masking.addGadget_isRobustPINI`: the share-wise addition.

## Implementation notes

The proof uses the syntactic support of each wire (`Cslib.Circuits.Program.wireSupport`).
The lemmas in the namespace `Masking.Support` follow the support through the builder.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Proposition 5.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The support of a wire in a builder state -/

namespace Support

variable {σ : Signature.{0}} {N : ℕ}

/-- The circuit inputs on which the wire `a` depends. -/
def supAt (s : BuildState σ N) (a : WireId) : Finset (Fin N) :=
  (resolve N s.size a).elim ∅ s.program.wireSupport

theorem supAt_input (s : BuildState σ N) (a : WireId) (ha : a < N) : supAt s a = {⟨a, ha⟩} := by
  simp [supAt, resolve, ha]

/-- A new gate keeps the support of the old wires. The support of the new wire is contained in the
union of the supports of its arguments. -/
theorem run_emitL (s : BuildState σ N) (op : σ.Op) (args : List WireId)
    (len : args.length = σ.Arity op) (ha : ∀ a ∈ args, a < N + s.size) :
    ∃ t, emitL op args s = (N + s.size, t) ∧ t.size = s.size + 1 ∧
      (∀ a < N + s.size, supAt t a = supAt s a) ∧
      ∀ b ∈ supAt t (N + s.size), ∃ a ∈ args, b ∈ supAt s a := by
  have hv : ∀ i : Fin (σ.Arity op), (resolve N s.size (args.getD i.val 0)).isSome := by
    intro i
    have hi : i.val < args.length := len.symm ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact (resolve_isSome_iff _ _ _).mpr (ha _ (List.getElem_mem hi))
  refine ⟨⟨s.size + 1, s.program.gate ⟨op, fun i =>
    (resolve N s.size (args.getD i.val 0)).get (hv i)⟩, s.ok, s.nextRand⟩, ?_, rfl, ?_, ?_⟩
  · simp only [emitL, len, ↓reduceIte, emit]
    rw [dite_eq_left hv]
  · intro a h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr h)
    have e : Wire.toId w.castSucc = a := by
      rw [← toId_of_resolve hw]
      cases w <;> rfl
    have hw' : resolve N (s.size + 1) a = some w.castSucc := by rw [← e, resolve_toId]
    simp only [supAt, hw, hw', Option.elim_some, Program.wireSupport_gate_castSucc]
  · intro b hb
    have hl : resolve N (s.size + 1) (N + s.size) = some (.gate (Fin.last s.size)) :=
      resolve_toId (.gate (Fin.last s.size))
    simp only [supAt, hl, Option.elim_some, Program.wireSupport_gate_last,
      Line.mem_inputSupport] at hb
    obtain ⟨i, hi⟩ := hb
    have hi' : i.val < args.length := len.symm ▸ i.isLt
    refine ⟨args.getD i.val 0, ?_, ?_⟩
    · rw [← List.getElem_eq_getD (h := hi')]
      exact List.getElem_mem hi'
    · rw [supAt, ← Option.some_get (hv i)]
      exact hi

/-- A map that emits one gate for each element of `xs`. If the support of the gate for each element
`a` is contained in `D a`, the support of gate `i` is contained in `D xs[i]`. -/
theorem run_mapM (F : ℕ → BuildM σ N WireId) (D : ℕ → Finset (Fin N)) (xs : List ℕ)
    (s : BuildState σ N)
    (h : ∀ a ∈ xs, ∀ u, ∃ v, F a u = (N + u.size, v) ∧ v.size = u.size + 1 ∧
      (∀ b < N + u.size, supAt v b = supAt u b) ∧ supAt v (N + u.size) ⊆ D a) :
    ∃ t, xs.mapM F s = ((List.range xs.length).map (N + s.size + ·), t) ∧
      t.size = s.size + xs.length ∧ (∀ b < N + s.size, supAt t b = supAt s b) ∧
      ∀ i (hi : i < xs.length), supAt t (N + s.size + i) ⊆ D xs[i] := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons a xs ih =>
    obtain ⟨u, eu, hu, ou, su⟩ := h a (by simp) s
    obtain ⟨t, et, ht, ot, st⟩ := ih u fun a ha => h a (by simp [ha])
    refine ⟨t, ?_, by rw [ht, hu, List.length_cons]; omega, ?_, ?_⟩
    · rw [List.mapM_cons]
      simp only [BuildM.bind_apply, BuildM.pure_apply, eu, et, hu, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero,
        Nat.add_assoc, Nat.add_comm 1]
    · intro b hb
      rw [ot b (by omega), ou b hb]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, ot _ (by omega)]
        exact su
      | succ i =>
        have e : N + s.size + (i + 1) = N + u.size + i := by omega
        rw [e]
        exact st i (by simpa using hi)

end Support

/-! ### Share-wise circuits with two inputs -/

variable {σ : Signature.{0}}

/-- The program of a share-wise gadget with one gate for each share index. -/
def sharewiseBody (op : σ.Op) (n : ℕ) : BuildM σ (2 * n + 0) (List (List WireId)) := do
  let outs ← (List.range n).mapM fun j => emitL op [shareId n 0 j, shareId n 1 j]
  pure [outs]

private theorem shareId_lt {n : ℕ} (u : Fin 2) (j : ℕ) (hj : j < n) :
    shareId n u j < 2 * n + 0 := by
  have h : u.val = 0 ∨ u.val = 1 := by omega
  change (n * u.val + j : ℕ) < (2 * n + 0 : ℕ)
  rcases h with h | h <;> rw [h] <;> omega

/-- The state after the program of a share-wise gadget: gate `j` depends on the shares with the
index `j` only. -/
private theorem sharewise_state (op : σ.Op) (hop : σ.Arity op = 2) (n : ℕ) :
    ∃ u, (sharewiseBody op n).run' = ([(List.range n).map (2 * n + 0 + ·)], u) ∧ u.size = n ∧
      ∀ i < n, ∀ a ∈ Support.supAt u (2 * n + 0 + i),
        a.val = shareId n 0 i ∨ a.val = shareId n 1 i := by
  let D : ℕ → Finset (Fin (2 * n + 0)) := fun j =>
    Finset.univ.filter fun a => a.val = shareId n 0 j ∨ a.val = shareId n 1 j
  obtain ⟨u, eu, hu, _, su⟩ := Support.run_mapM
    (fun j => emitL op [shareId n 0 j, shareId n 1 j]) D (List.range n)
    (BuildState.empty σ (2 * n + 0)) (by
      intro j hj v
      have hj := List.mem_range.mp hj
      have h₀ : shareId n 0 j < 2 * n + 0 := shareId_lt 0 j hj
      have h₁ : shareId n 1 j < 2 * n + 0 := shareId_lt 1 j hj
      obtain ⟨w, ew, hw, ow, sw⟩ := Support.run_emitL v op [shareId n 0 j, shareId n 1 j]
        hop.symm (by
          intro a ha
          rcases (by simpa using ha : a = shareId n 0 j ∨ a = shareId n 1 j) with rfl | rfl
          · exact Nat.lt_add_right _ h₀
          · exact Nat.lt_add_right _ h₁)
      refine ⟨w, ew, hw, ow, fun b hb => ?_⟩
      obtain ⟨a, ha, hb⟩ := sw b hb
      rcases (by simpa using ha : a = shareId n 0 j ∨ a = shareId n 1 j) with rfl | rfl
      · rw [Support.supAt_input v _ h₀, Finset.mem_singleton] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl (congrArg Fin.val hb)⟩
      · rw [Support.supAt_input v _ h₁, Finset.mem_singleton] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (congrArg Fin.val hb)⟩)
  rw [List.length_range] at eu hu
  refine ⟨u, ?_, hu.trans (Nat.zero_add n), fun i hi a ha => ?_⟩
  · change ((List.range n).mapM (fun j => emitL op [shareId n 0 j, shareId n 1 j]) >>=
      fun z => pure [z]) (BuildState.empty σ (2 * n + 0)) = _
    simp only [BuildM.bind_apply, eu, BuildM.pure_apply]
    rfl
  · have h := su i (by simpa using hi) ha
    rw [List.getElem_range] at h
    exact (Finset.mem_filter.mp h).2

/-- A share-wise gadget with one gate for each share index is glitch-robust PINI for each order
and for each set of registers. -/
theorem sharewise_isRobustPINI {V : Type*} [Inhabited V] [DecidableEq V] [Fintype V]
    (I : Interpretation σ V) (op : σ.Op) (hop : σ.Arity op = 2) (n t : ℕ)
    (isReg : Fin (MaskedCircuit.build 2 n n 1 0 (sharewiseBody op n)).size → Bool) :
    IsRobustPINI ((MaskedCircuit.build 2 n n 1 0 (sharewiseBody op n)).toGadget I)
      (RegisterCircuit.mk _ isReg).glitchExt t := by
  obtain ⟨u, e, hu, su⟩ := sharewise_state op hop n
  let c := MaskedCircuit.build 2 n n 1 0 (sharewiseBody op n)
  have hs : c.size = n := by
    change (sharewiseBody op n).run'.2.size = n
    rw [e]
    exact hu
  have hlt (i : Fin c.size) : i.val < n := Nat.lt_of_lt_of_eq i.isLt hs
  have hsup (i : Fin c.size) (a : Fin (2 * n + 0)) (ha : a ∈ c.program.wireSupport (.gate i)) :
      a.val = shareId n 0 i ∨ a.val = shareId n 1 i := by
    have hr : resolve (2 * n + 0) (sharewiseBody op n).run'.2.size (2 * n + 0 + i.val) =
        some (.gate i) := resolve_toId (Wire.gate i)
    have h : c.program.wireSupport (.gate i) =
        Support.supAt (sharewiseBody op n).run'.2 (2 * n + 0 + i.val) := by
      rw [Support.supAt, hr]
      rfl
    rw [h, e] at ha
    exact su i.val (hlt i) a ha
  have hsrc (a : Fin (2 * n + 0)) (l : Fin 2) (j j' : Fin n)
      (ha : a.val = shareId n 0 j ∨ a.val = shareId n 1 j)
      (h : stdSrc 2 n 0 a = .inl (l, j')) : j' = j := by
    have key (v : Fin 2) (hv : a.val = shareId n v j) : j' = j := by
      have e' := stdSrc_shareId 2 n 0 v j (shareId_lt v j j.isLt)
      rw [show (⟨shareId n v j, shareId_lt v j j.isLt⟩ : Fin (2 * n + 0)) = a from
        Fin.ext hv.symm, h] at e'
      exact congrArg Prod.snd (Sum.inl_injective e')
    exact ha.elim (key 0) (key 1)
  let idx : Wire (2 * n + 0) c.size → Fin n := Wire.elim
    (fun a => (stdSrc 2 n 0 a).elim Prod.snd fun q => q.elim0) (fun i => ⟨i.val, hlt i⟩)
  refine RegisterCircuit.isRobustPINI_of_wireSupport ⟨c, isReg⟩ I idx ?_ ?_ t
  · rintro (a | i) b hb l j hj
    · have hb : b = a := by simpa using hb
      have hj : stdSrc 2 n 0 b = .inl (l, j) := hj
      rw [hb] at hj
      change j = (stdSrc 2 n 0 a).elim Prod.snd fun q => q.elim0
      rw [hj]
      rfl
    · exact hsrc b l ⟨i.val, hlt i⟩ j (hsup i b hb) hj
  · intro k j w hw
    rw [Subsingleton.elim k 0] at hw
    let i : Fin c.size := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hs.symm⟩
    have ho : c.out 0 j =
        resolve (2 * n + 0) (sharewiseBody op n).run'.2.size (2 * n + 0 + j.val) := by
      simp [c, MaskedCircuit.build, e]
    have hr : resolve (2 * n + 0) (sharewiseBody op n).run'.2.size (2 * n + 0 + j.val) =
        some (.gate i) := resolve_toId (Wire.gate i)
    have hw : c.out 0 j = some w := hw
    rw [ho, hr] at hw
    rw [← Option.some.inj hw]
    rfl

/-- The share-wise XOR is glitch-robust PINI for each number of shares, each word size, each
order, and each set of registers. The case without registers is `isReg = fun _ => false`. -/
theorem xorGadget_isRobustPINI (n k t : ℕ) (isReg : Fin (xorGadget n k).size → Bool) :
    IsRobustPINI ((xorGadget n k).toGadget (wordInterp k))
      (RegisterCircuit.mk (xorGadget n k) isReg).glitchExt t :=
  sharewise_isRobustPINI (wordInterp k) .xor rfl n t isReg

/-- The share-wise addition is glitch-robust PINI for each number of shares, each word size, each
order, and each set of registers. -/
theorem addGadget_isRobustPINI (n k t : ℕ) (isReg : Fin (addGadget n k).size → Bool) :
    IsRobustPINI ((addGadget n k).toGadget (wordInterp k))
      (RegisterCircuit.mk (addGadget n k) isReg).glitchExt t :=
  sharewise_isRobustPINI (wordInterp k) .add rfl n t isReg

end Masking
