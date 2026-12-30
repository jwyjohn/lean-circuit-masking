/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinMerge
public import Masking.Explore.PINIConv.UnitMasks

/-!
# Depth recurrences for the interval tree after register erasure

Every share retains a path through its ancestors. Use the shortest of
these paths for a lower bound at every output and the longest upper
estimate for all gates.
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open Cslib.Circuits PINIMixed PINIMixed.Pipeline

variable {n k l r h a b : ℕ}

/-- Lower bound valid at each output. -/
def floor (n k : ℕ) : ℕ :=
  if _ : 2 ≤ n then min (floor (n/2) k) (floor (n-n/2) k) + low n k else 0
termination_by n
decreasing_by all_goals omega

/-- Upper bound valid even at unused gates. -/
def ceiling (n k : ℕ) := UnitDepth.span (fun i => high i k) n

/-- Split both endpoints at a nontrivial node. -/
theorem split (k : ℕ) (hn : 2 ≤ n) :
    floor n k = min (floor (n/2) k) (floor (n-n/2) k) + low n k ∧
    ceiling n k = max (ceiling (n/2) k) (ceiling (n-n/2) k) + high n k := by
  constructor
  · rw [floor,dite_eq_left hn]
  unfold ceiling
  rw [UnitDepth.span,dite_eq_left hn]

private def Covers (A : Interval.Plan n k (0 : Fin 1) h) :=
  Path A.box.stage 0 0 (floor n k) (ceiling n k)

private theorem leaf (k : ℕ) (e : h ≤ 1) :
    Covers (Interval.leaf k (0 : Fin 1) h e) := by
  unfold Covers ceiling
  rw [floor,dite_eq_right (by decide),UnitDepth.span,dite_eq_right (by decide)]
  exact delay_path 1 k (0 : Fin 1) (h*Prefix.addDepth k)

private theorem join (hl : Interval.Fits l h) (hr : Interval.Fits r h) (hn : 2 ≤ l+r)
    (he : l = (l+r)/2) (L : Interval.Plan l k (0 : Fin 1) h)
    (R : Interval.Plan r k (0 : Fin 1) h) (a : Covers L) (b : Covers R) :
    Covers (Interval.join hl hr hn he L R (Merge.add k l r hn) (Merge.add_refl hn)) := by
  unfold Covers at *
  rw [(split k hn).1,(split k hn).2,← he,Nat.add_sub_cancel_left]
  simp only [Interval.join]
  exact (a.adjacent b L.refl R.refl (L.box.depth.trans R.box.depth.symm)).seq (merge k hn)

private theorem transport (e : l = n) {A : Interval.Plan l k (0 : Fin 1) h} (a : Covers A) :
    Covers (n := n) (e ▸ A) := by subst n; exact a

private theorem tree (h n : ℕ) (e : Interval.Fits n h) :
    Covers (Interval.build k (0 : Fin 1) h n e) := by
  induction h generalizing n with
  | zero =>
    have : n = 1 := by unfold Interval.Fits at e; norm_num at e; omega
    subst n
    exact leaf k (show 0 ≤ 1 by decide)
  | succ h ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨hl,hr⟩ := Interval.split hn e
      have eq : n/2 + (n-n/2) = n := by omega
      have h2 : 2 ≤ n/2 + (n-n/2) := by omega
      have hj := join hl hr h2 (by omega) _ _ (ih _ hl) (ih _ hr)
      unfold Interval.build
      simp only [dite_eq_left hn]
      exact transport eq hj
    have hp : 0 < 2^(h+1) := Nat.two_pow_pos _
    have : n = 1 := by unfold Interval.Fits at e; omega
    subst n
    have hh : h+1 ≤ 1 := by
      by_contra! h2
      have := Nat.pow_le_pow_right (n := 2) (by decide) h2
      unfold Interval.Fits at e
      omega
    exact leaf k hh

private theorem plan (k : ℕ) (hn : 0 < n) : Covers (Interval.convert n k (0 : Fin 1)) := by
  unfold Interval.convert
  rw [dite_eq_right (by omega)]
  exact tree _ _ _

private theorem layout {A : Stage n k (Fin 1) (Fin 1)} (path : Path A 0 0 a b) :
    Bound A.layout.next b ∧ ∀ i, a ≤ ht (A.layout.result 0 i) := by
  let raw := fun (i : Fin 1) (j : Fin n) =>
    let y := Fin.castAdd A.r (finProdFinEquiv (i,j))
    (port (f := fun u : A.ctx.Run => u.1 i j) A.start y
      (by intro u; simp [Stage.ctx,Stage.input,y,stdSrc])).use
      (T := fun u v => A.localView u v j) (fun _ _ h => h i)
  let tape := fun j : Fin A.r => port (f := fun u : A.ctx.Run => u.2 j)
    A.start (Fin.natAdd (1*n) j) (by intro u; simp [Stage.ctx,Stage.input,stdSrc])
  obtain ⟨g,f,_⟩ := path A.ctx A.start 0 (fun u => u.1) (fun u => u.2)
    (fun j u v => A.localView u v j) (Nat.zero_add A.d).le raw tape
    (fun l => ⟨.inr l,fun _ _ h => h⟩) (fun _ _ => le_rfl) (fun _ => rfl) (Nat.zero_add b).le
  refine ⟨g.bound ?_,fun i => (Nat.zero_add a).ge.trans (f i)⟩
  rintro (i | j)
  · exact Nat.zero_le _
  exact j.elim0

/-- Apply the stage certificate to the actual emitted gates and their erasure. -/
theorem interval (k : ℕ) (hn : 0 < n) :
    floor n k ≤ (pairRecA2B n k).depth (fun _ => 1) ∧
      (pairRecA2B n k).depth (fun _ => 1) ≤ ceiling n k := by
  let A := (Interval.convert n k (0 : Fin 1)).box.stage
  obtain ⟨u,f⟩ := layout (A := A) (plan k hn)
  rw [pairRecA2B,UnitDepth.erased]
  let j : Fin n := ⟨0,hn⟩
  exact ⟨(f j).trans (Finset.le_sup (Finset.mem_univ (A.layout.result 0 j).w)),
    Finset.sup_le fun w _ => u w⟩

/-- The lower estimate holds at each output, including one on a shorter path. -/
theorem output (k : ℕ) (hn : 0 < n) (i : Fin n) :
    floor n k ≤ UnitDepth.profile (pairRecA2B n k) i := by
  let A := (Interval.convert n k (0 : Fin 1)).box.stage
  let c := robustRecA2B n k
  have h := (layout (A := A) (plan k hn)).2 i
  have input : (pairRecA2B n k).inputVec (fun _ _ => (0 : ℕ)) (fun _ => 0) = fun _ => 0 := by
    ext j
    unfold MaskedCircuit.inputVec
    split <;> rfl
  unfold UnitDepth.profile UnitDepth.value
  change floor n k ≤ (pairRecA2B n k).program.trace (depthInterpretation (fun _ => 1))
    ((pairRecA2B n k).inputVec (fun _ _ => 0) (fun _ => 0))
    ((Erase.lower c.program).wire (A.layout.result 0 i).w)
  rw [input]
  exact h.trans_eq (Erase.trace c.program (depthInterpretation (fun _ => 1))
    (fun _ => 0) (A.layout.result 0 i).w).symm

/-- At least one output attains the lower estimate. -/
theorem peak (k : ℕ) (hn : 0 < n) :
    floor n k ≤ UnitDepth.outPeak (pairRecA2B n k) := by
  let i : Fin n := ⟨0,hn⟩
  refine (output k hn i).trans ?_
  unfold UnitDepth.outPeak Depth.peak
  change _ ≤ List.foldr (· ⊔ ·) (⊥ : ℕ) _
  rw [List.foldr_sup_eq_sup_toFinset]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))

end Masking.PINIConv.Heights
