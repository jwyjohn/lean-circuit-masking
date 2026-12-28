/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Circuit

/-!
# Reduction to one bit for independent identical bit positions

For a nonempty word and a program of identical bitwise operations, the same
simulation sets work for the word program and for its Boolean interpretation.
Project to one bit in one direction. Combine independent permutations of the
random bits in the other direction.
-/

@[expose] public section

namespace Masking.FastCheck

open Cslib.Circuits

variable {k u g n o r : ℕ} {ι κ : Type*}

/-- A sufficient syntactic test for identical independent operations at each bit.
For example, the test rejects the identity shift `.shl 0`. -/
def bitwiseOp : WordOp k → Bool
  | .and | .or | .xor | .not => true
  | .const c => c == 0 || c == BitVec.allOnes k
  | _ => false

/-- Check the gate condition in a single traversal of the program. -/
def bitwiseProgram (p : Program (wordSignature k) u g) : Bool :=
  p.foldl (fun ok line => ok && bitwiseOp line.op) true

/-- Every line of a program that passes the check has an allowed operation. -/
theorem bitwise_lines {p : Program (wordSignature k) u g}
    (h : bitwiseProgram p = true) : ∀ j, bitwiseOp (p.lines j).op = true := by
  induction p with
  | empty => exact fun j => Fin.elim0 j
  | gate p line ih =>
    change (bitwiseProgram p && bitwiseOp line.op) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hp, hl⟩ := h
    intro j
    cases j using Fin.lastCases with
    | last => simpa using hl
    | cast j => simpa using ih hp j

/-- For positive widths, read bit zero of the operation on arguments with identical bits.
For an operation accepted by `bitwiseOp` this gives the common Boolean operation. -/
def columnInterp (k : ℕ) : Interpretation (wordSignature k) Bool
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1
  | .xor, x => x 0 ^^ x 1
  | .not, x => !x 0
  | .const c, _ => c.getLsbD 0
  | op, x => (wordInterp k op (fun j => if x j then BitVec.allOnes k else 0)).getLsbD 0

private theorem op_column (op : WordOp k) (h : bitwiseOp op = true)
    (x : Fin ((wordSignature k).Arity op) → BitVec k) (b : Fin k) :
    (wordInterp k op x).getLsbD b.val =
      columnInterp k op (fun i => (x i).getLsbD b.val) := by
  cases op <;> simp [bitwiseOp] at h
  · rcases h with rfl | rfl <;>
      simp [wordInterp, columnInterp, b.isLt, Nat.zero_lt_of_lt b.isLt]
  all_goals simp [wordInterp, columnInterp, b.isLt]

private theorem trace_column (p : Program (wordSignature k) u g)
    (h : ∀ j, bitwiseOp (p.lines j).op = true) (x : Fin u → BitVec k) (b : Fin k)
    (w : Wire u g) :
    (p.trace (wordInterp k) x w).getLsbD b.val =
      p.trace (columnInterp k) (fun i => (x i).getLsbD b.val) w := by
  let project := fun v : BitVec k => v.getLsbD b.val
  have he : project ∘ p.eval (wordInterp k) x = p.eval (columnInterp k) (project ∘ x) := by
    apply Program.eq_eval_of_forall_lines_eval
    intro j
    rw [Function.comp_apply, ← p.lines_eval (wordInterp k) x j]
    unfold Line.eval project
    rw [op_column _ (h j) _ b]
    congr 1
    funext i
    simp only [Function.comp_apply]
    cases (p.lines j).wires i <;> rfl
  cases w with
  | input => rfl
  | gate j => exact congrFun he j

private noncomputable def columns (k : ℕ) : BitVec k ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun v i => v.getLsbD i.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i, hi⟩, ?_⟩
    rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin])

private noncomputable def splitWords (k r : ℕ) :
    (Fin r → BitVec k) ≃ (Fin k → Fin r → Bool) :=
  ((Equiv.refl _).arrowCongr (columns k)).trans (Equiv.piComm _)

private theorem one_column (b : Fin k) {T : Type} [DecidableEq T] (f : (Fin r → Bool) → T) :
    SameDist (fun ρ => f (splitWords k r ρ b)) f := by
  let e := (splitWords k r).trans (Equiv.piSplitAt b (fun _ => Fin r → Bool))
  exact (sameDist_comp_equiv e (fun p => f p.1)).trans (sameDist_fst f)

private theorem obs_column (c : MaskedCircuit (wordSignature k) ι κ n o)
    (h : ∀ j, bitwiseOp (c.program.lines j).op = true)
    (P : Finset (Option (Wire c.inputCount c.size))) (b : Fin k)
    (x : ι → Fin n → BitVec k) (ρ : Fin c.randCount → BitVec k) (w : P) :
    columns k ((c.toGadget (wordInterp k)).obs P x ρ w) b =
      (c.toGadget (columnInterp k)).obs P (fun i j => columns k (x i j) b)
        (splitWords k _ ρ b) w := by
  rcases w with ⟨_ | w, _⟩
  · change (0 : BitVec k).getLsbD b.val = false
    simp
  · have hi : (fun a => (c.inputVec x ρ a).getLsbD b.val) =
        c.inputVec (fun i j => columns k (x i j) b) (splitWords k _ ρ b) := by
      funext a
      unfold MaskedCircuit.inputVec
      cases c.src a <;> rfl
    exact (trace_column c.program h (c.inputVec x ρ) b w).trans
      (congrArg (fun z => c.program.trace (columnInterp k) z w) hi)

/-- For a positive width and gates accepted by `bitwiseOp`, a simulation family
works on words exactly when it works on one bit. -/
theorem bitwise_simulatable_iff (c : MaskedCircuit (wordSignature k) ι κ n o) (hk : 0 < k)
    (h : ∀ j, bitwiseOp (c.program.lines j).op = true)
    (P : Finset (Option (Wire c.inputCount c.size))) (S : ι → Finset (Fin n)) :
    Simulatable ((c.toGadget (wordInterp k)).obs P) S ↔
      Simulatable ((c.toGadget (columnInterp k)).obs P) S := by
  let bits := (c.toGadget (columnInterp k)).obs P
  let words := (c.toGadget (wordInterp k)).obs P
  constructor
  · intro hs x y ha
    let b : Fin k := ⟨0, hk⟩
    let lift := fun (z : ι → Fin n → Bool) i j => (columns k).symm (fun _ => z i j)
    let read := fun (v : P → BitVec k) w => columns k (v w) b
    have he (z : ι → Fin n → Bool) : SameDist (read ∘ words (lift z)) (bits z) := by
      have hz : read ∘ words (lift z) = fun ρ => bits z (splitWords k _ ρ b) := by
        funext ρ w
        simpa only [Function.comp_apply, read, words, bits, lift, Equiv.apply_symm_apply]
          using obs_column c h P b (lift z) ρ w
      rw [hz]
      exact one_column b (bits z)
    have hs' := hs (lift x) (lift y) (by intro i j hj; simp only [lift, ha i j hj])
    exact (he x).symm.trans ((hs'.comp read).trans (he y))
  · intro hs x y ha
    let project := fun (z : ι → Fin n → BitVec k) (b : Fin k) i j => columns k (z i j) b
    have hcol (b : Fin k) := (hs (project x b) (project y b)
      (by intro i j hj; simp only [project, ha i j hj])).exists_equiv
    let e := splitWords k c.randCount
    let perm := Equiv.piCongrRight fun b => (hcol b).choose
    apply sameDist_of_equiv (e.trans (perm.trans e.symm))
    intro ρ
    funext w
    apply (columns k).injective
    funext b
    rw [obs_column c h, obs_column c h]
    change bits (project y b) (e (e.symm (perm (e ρ))) b) w =
      bits (project x b) (e ρ b) w
    rw [Equiv.apply_symm_apply]
    exact congrFun ((hcol b).choose_spec (e ρ b)) w

/-- Use the Boolean interpretation for a positive width when `bitwiseProgram` succeeds.
Use the full word interpretation for all other programs. -/
def wordSupport [Fintype ι] [DecidableEq ι] [FinEnum ι]
    (c : MaskedCircuit (wordSignature k) ι κ n o) : Support (c.toGadget (wordInterp k)) :=
  if h : 0 < k ∧ bitwiseProgram c.program = true then
    let s := direct c (columnInterp k) finTwoEquiv.symm
    { arity := s.arity
      index := s.index
      need := s.need
      correct := fun P S =>
        (bitwise_simulatable_iff c h.1 (bitwise_lines h.2) P S).trans (s.correct P S) }
  else
    direct c (wordInterp k) BitVec.equivFin.toEquiv

end Masking.FastCheck
