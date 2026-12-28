/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin
public import Masking.Explore.New.Trace
import Mathlib.Tactic.FinCases

/-!
# A two-share SNI conversion with one random word

Let the input shares be `a,b` and let the fresh word be `r`.
Use Goubin's identity for `x = a XOR b XOR r` with auxiliary word `a`.
The two XORs inside the subtractions simplify to `b XOR r` and `b`.
The second output is the fresh word itself.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- Five XORs and two subtractions convert two Boolean shares to two arithmetic
shares with a fresh second share. -/
def oneWordB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let v ← Word.xor b r
  let x ← Word.xor a v
  let u ← Word.sub v a
  let t ← Word.xor u x
  let g ← Word.xor a r
  let p ← Word.sub b g
  let y ← Word.xor p t
  pure [[y, r]]

/-- The seven-gate circuit with the standard input layout. -/
def oneWordB2A (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (oneWordB2ABody k)

/-- The program allocates exactly one word and has valid wire references. -/
theorem oneWordB2A_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 1 (oneWordB2ABody k) = true := rfl

/-- The circuit uses one random word. -/
theorem oneWordB2A_randCount (k : ℕ) : (oneWordB2A k).randCount = 1 := rfl

/-- The program has seven gates in total. -/
theorem oneWordB2A_size (k : ℕ) : (oneWordB2A k).size = 7 := rfl

/-- The program contains exactly five XORs and two subtractions. -/
theorem oneWordB2A_countOps (k : ℕ) :
    (oneWordB2A k).countOps (fun op => op matches .xor) = 5 ∧
    (oneWordB2A k).countOps (fun op => op matches .sub) = 2 := ⟨rfl, rfl⟩

/-- `WordOp.IsXorAffine` classifies two operations outside the XOR-affine
basis by their names at every width. -/
theorem oneWordB2A_xorNonlinearCount (k : ℕ) : (oneWordB2A k).xorNonlinearCount = 2 := rfl

private def values {k : ℕ} {V : Type} (I : Interpretation (wordSignature k) V)
    (a b r : V) : List V :=
  let v := I .xor ![b,r]
  let x := I .xor ![a,v]
  let u := I .sub ![v,a]
  let t := I .xor ![u,x]
  let g := I .xor ![a,r]
  let p := I .sub ![b,g]
  [a,b,r,v,x,u,t,g,p,I .xor ![p,t]]

private theorem oneWordTrace {k : ℕ} {V : Type} [Inhabited V]
    (I : Interpretation (wordSignature k) V) (x : Fin 3 → V) :
    Word.TraceList I (oneWordB2ABody k).run'.2 x (values I (x 0) (x 1) (x 2)) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h : Word.TraceList I s x [x 0, x 1, x 2] := Word.TraceList.inputs I s rfl x
  have h := h.push .xor [1,2] rfl (by simp)
  have h := h.push .xor [0,3] rfl (by simp)
  have h := h.push .sub [3,0] rfl (by simp)
  have h := h.push .xor [5,4] rfl (by simp)
  have h := h.push .xor [0,2] rfl (by simp)
  have h := h.push .sub [1,7] rfl (by simp)
  have h := h.push .xor [8,6] rfl (by simp)
  have args (vs : List V) (a b : WireId) :
      (fun i : Fin 2 => vs.getD ([a,b].getD i.val 0) default) =
        ![vs.getD a default, vs.getD b default] := by
    funext i
    fin_cases i <;> rfl
  simp only [args] at h
  exact h

/-- With unit cost for each gate, the longest path contains four gates. -/
theorem oneWordB2A_depth (k : ℕ) : (oneWordB2A k).depth (fun _ => 1) = 4 := by
  let I := depthInterpretation (σ := wordSignature k) (fun _ => 1)
  have t : Word.TraceList I (oneWordB2ABody k).run'.2 (fun _ => 0)
      [0,0,0,1,2,2,3,1,2,4] := oneWordTrace I (fun _ => 0)
  have he : gateDepths (oneWordB2A k).program (fun _ => 1) =
      (fun i : Fin 7 => [0,0,0,1,2,2,3,1,2,4][3 + i.val]'(by simp; omega)) :=
    funext (fun i => t.gate i)
  unfold MaskedCircuit.depth weightedDepth
  rw [he]
  change (Finset.univ : Finset (Fin 7)).sup
    (fun i => [0,0,0,1,2,2,3,1,2,4][3 + i.val]'(by simp; omega)) = 4
  decide

variable {k : ℕ}

private theorem convert (a b r : BitVec k) :
    (b - (a ^^^ r)) ^^^ (((b ^^^ r) - a) ^^^ (a ^^^ (b ^^^ r))) = (a ^^^ b) - r := by
  have h := goubinB2AFn_eq (a ^^^ (b ^^^ r)) r a
  unfold goubinB2AFn goubinPhi at h
  rw [show a ^^^ (b ^^^ r) ^^^ (a ^^^ r) = b by
        rw [show a ^^^ (b ^^^ r) ^^^ (a ^^^ r) = b ^^^ (a ^^^ a) ^^^ (r ^^^ r) by ac_rfl]
        simp,
      show a ^^^ (b ^^^ r) ^^^ a = b ^^^ r by
        rw [BitVec.xor_comm _ a, ← BitVec.xor_assoc]
        simp,
      show a ^^^ (b ^^^ r) ^^^ r = a ^^^ b by simp [BitVec.xor_assoc]] at h
  exact h

private theorem gateValues (i : Fin 7) :
    ((oneWordB2A k).toGadget (wordInterp k)).wire (some (.gate i)) =
      (fun x (r : Fin 1 → BitVec k) =>
        (values (wordInterp k) (x 0 0) (x 0 1) (r 0)).getD (3 + i.val) 0) := by
  funext x r
  have t := oneWordTrace (wordInterp k) ((oneWordB2A k).inputVec x r)
  exact (t.gate i).trans (List.getElem_eq_getD _)

/-- Each choice of coins gives the unique arithmetic pair with second share `r 0`. -/
theorem oneWordB2A_output (x : Fin 1 → Fin 2 → BitVec k) (r : Fin 1 → BitVec k) :
    ((oneWordB2A k).toGadget (wordInterp k)).output x r 0 =
      ![(x 0 0 ^^^ x 0 1) - r 0, r 0] := by
  funext j
  fin_cases j
  · exact (congrFun (congrFun (gateValues 6) x) r).trans (convert (x 0 0) (x 0 1) (r 0))
  · rfl

/-- The sum of the two output shares is the XOR of the two input shares. -/
theorem oneWordB2A_implements (k : ℕ) :
    Implements ((oneWordB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) id := by
  intro x r i
  rw [Subsingleton.elim i 0, oneWordB2A_output x r]
  simp [addEncoding, Fin.sum_univ_two, xorEncoding, xorSum_two]

private theorem readCoin : Function.Bijective (fun r : Fin 1 → BitVec k => r 0) :=
  (Equiv.funUnique (Fin 1) (BitVec k)).bijective

private theorem outputSim (j : Fin 2) :
    Simulatable (((oneWordB2A k).toGadget (wordInterp k)).wire ((oneWordB2A k).out 0 j))
      (fun _ => ∅) := by
  apply simulatable_empty_of_isUniform
  intro x
  change IsUniform (fun r : Fin 1 → BitVec k =>
    ((oneWordB2A k).toGadget (wordInterp k)).output x r 0 j)
  simp only [oneWordB2A_output x]
  fin_cases j
  · have h : Function.Involutive (fun a : BitVec k => (x 0 0 ^^^ x 0 1) - a) :=
      fun a => by simp
    exact isUniform_of_bijective (h.bijective.comp readCoin)
  · exact isUniform_of_bijective readCoin

private theorem maskedWire (i j : Fin 2) (f : BitVec k → BitVec k → BitVec k) :
    ∃ S : Fin 1 → Finset (Fin 2), (∀ l, (S l).card ≤ 1) ∧
      Simulatable (fun x (r : Fin 1 → BitVec k) => f (x 0 i) (x 0 j ^^^ r 0)) S := by
  refine ⟨fun _ => {i}, by simp, ?_⟩
  intro x y h
  have uniform (z : BitVec k) : IsUniform (fun r : Fin 1 → BitVec k => z ^^^ r 0) :=
    (isUniform_of_bijective readCoin).comp_bijective
      (Function.Involutive.bijective (f := (z ^^^ ·)) (fun a => by simp [← BitVec.xor_assoc]))
  dsimp only
  rw [h 0 i (by simp)]
  exact ((uniform (x 0 j)).sameDist (uniform (y 0 j))).comp (f (y 0 i))

/-- Every single wire is simulatable from one input share at most.
Each output by itself needs no input share. -/
theorem oneWordB2A_isSNI (k : ℕ) :
    IsSNI ((oneWordB2A k).toGadget (wordInterp k)) 1 := by
  apply isSNI_one_of_wire
  · rintro (_ | (i | j))
    · exact ⟨fun _ => ∅, by simp, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
    · change Fin 3 at i
      fin_cases i
      · exact maskedWire 0 1 (fun a _ => a)
      · exact maskedWire 1 0 (fun b _ => b)
      · exact ⟨fun _ => ∅, by simp, outputSim 1⟩
    · change Fin 7 at j
      rw [gateValues j]
      fin_cases j
      · exact maskedWire 0 1 (fun _ v => v)
      · exact maskedWire 0 1 (· ^^^ ·)
      · exact maskedWire 0 1 (fun a v => v - a)
      · exact maskedWire 0 1 (fun a v => (v - a) ^^^ (a ^^^ v))
      · exact maskedWire 1 0 (fun _ g => g)
      · exact maskedWire 1 0 (· - ·)
      · rw [← gateValues]
        exact ⟨fun _ => ∅, by simp, outputSim 0⟩
  · intro i j
    rw [Subsingleton.elim i 0]
    exact outputSim j

/-- The circuit is first-order probing secure on uniform Boolean input sharings. -/
theorem oneWordB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((oneWordB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1 :=
  (oneWordB2A_isSNI k).isProbingSecure (xorEncoding_isPrivate 1 k)

end Masking
