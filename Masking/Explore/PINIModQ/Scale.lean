/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Reciprocal
public import Masking.Explore.PINIMixed.CarryBounds
public import Masking.Explore.PINIMixed.TableSelect
public import Masking.LowerBounds.AndCount.Words

/-!
# Local multiplication by a public natural number

Read the binary digits from high to low. Each digit after the leading
one costs a doubling. Each nonzero digit after it costs one more sum.
Add the public rounding offset to position zero only.
-/

@[expose] public section

namespace Masking.PINIModQ.Compress
open BCZ PINIMixed PINIMixed.Pipeline

/-- Number of additions in the binary multiplication by a positive constant. -/
def mulGates (c : ℕ) : ℕ :=
  if c ≤ 1 then 0 else mulGates (c/2) + 1 + c%2
termination_by c

/-- Each digit after the leading one costs at most two gates. -/
theorem mulGates_le (c : ℕ) : mulGates c ≤ 2*Nat.log 2 c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rw [mulGates]
    split
    · omega
    have := ih (c/2) (by omega)
    rw [Nat.log_div_base] at this
    have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ c by omega)
    omega

variable {k : ℕ} {C : Context k} {p : Pipeline.Block C} {v : C.Run → BitVec k} {z : ℕ} {S : Rel C}

/-- Compile one public multiplication using only wires in the same cone. -/
def mulPin (hs : Safe C S) (a : Pin p v z S) (c : ℕ) (hc : 0 < c) :
    Step p (mulGates c) 0 (fun b => Pin b (fun u => BitVec.ofNat k ((v u).toNat*c)) z S) := by
  rw [mulGates]
  split
  · exact stay p (a.cast (by intro u; simp [show c = 1 by omega]) rfl)
  let m := mulPin hs a (c/2) (by omega)
  let s := binary .add hs m.result m.result
  let t := m.follow s
  let y := s.result.cast (fun _ => rfl) (max_self z)
  by_cases h : c%2 = 0
  · refine (t.give (y.cast ?_ rfl)).cost (by omega) rfl
    intro u
    change BitVec.ofNat k _ + BitVec.ofNat k _ = _
    rw [← BitVec.ofNat_add,← Nat.mul_add,show c/2+c/2 = c by omega]
  · let w := binary .add hs y (t.keep a)
    refine ((t.follow w).give (w.result.cast ?_ (max_self z))).cost (by omega) rfl
    intro u
    change BitVec.ofNat k _ + BitVec.ofNat k _ + v u = _
    rw [← BitVec.ofNat_add,← Nat.mul_add, show c/2+c/2 = c-1 by omega]
    conv => rhs; arg 2; arg 2; rw [← Nat.sub_add_cancel hc]
    rw [Nat.mul_succ,BitVec.ofNat_add]
    simp
termination_by c

/-- Before the conversion each row holds its scaled word plus its share of the bias. -/
def prepare (k q d : ℕ) (a : BitVec k) (j : ℕ) :=
  BitVec.ofNat k (a.toNat * factor k q) + (if j = 0 then BitVec.ofNat k (half k d) else 0)

/-- Cost of one local product per input and a single public bias. -/
def prepGates (n k q : ℕ) := n*mulGates (factor k q) + if n = 0 then 0 else 2

/-- Arithmetic preprocessing has no register and no random port. -/
def preprocess (n k q d : ℕ) : Stage n k (Fin 1) (Fin 1) where
  toModel := localModel (prepGates n k q) 0 0 (fun x j => prepare k q d (x 0 j) j.val)
  sim P _ _ := ⟨P,le_rfl,fun _ hi => Finset.mem_union_right _ hi,
    fun _ _ _ => ⟨Equiv.refl _,fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩⟩
  build := by
    dsimp only [Model.Build,localModel]
    intro C p z x _ s _ inputs _ safe
    have hs (j : Fin n) : Safe C (s j) := (safe j).weaken (fun _ _ e => e.1)
    let t := tabulate (f := fun j u => BitVec.ofNat k ((x u 0 j).toNat*factor k q))
      (s := s) p (mulGates (factor k q)) 0 z
      (fun _ keep j => mulPin (hs j) (keep (inputs 0 j)) _ (Nat.succ_pos _))
    by_cases h : n = 0
    · refine (t.give (fun _ j => False.elim (by have := j.isLt; omega))).cost ?_ (Nat.mul_zero _)
      simp [prepGates,h]
    let i := (⟨0,by omega⟩ : Fin n)
    let l := Table.lit t.next (hs i) (BitVec.ofNat k (half k d))
    let u := binary .add (hs i) (l.keep (t.result i)) l.result
    let a := (t.follow l).follow u
    refine (a.give (fun _ j => ?_)).cost ?_ (by simp)
    · by_cases e : j.val = 0
      · have eq : j = i := Fin.ext e
        subst j
        exact (u.result.cast (fun _ => rfl) (Nat.max_zero z)).use (fun _ _ f => f.1)
      · exact ((u.keep (l.keep (t.result j))).cast
          (by intro v; simp [prepare,e]) rfl).use (fun _ _ f => f.1)
    · simp [prepGates,h,Nat.add_assoc]

/-- Each high output slice uses one logical shift at its input depth. -/
def extract (n k d : ℕ) : Op n k 1 1 (fun x _ => x 0 >>> (k-d)) n 0 0 0 :=
  ⟨localStage 1 0 0 (fun x j => x 0 j >>> (k-d)) (fun _ _ _ _ _ _ hs p =>
      Table.unary (.shr (k-d)) hs (p 0)),
    fun x _ _ => xorSum_map (· >>> (k-d)) (by simp) (isXorLinear_ushiftRight _) (x 0),
    Nat.mul_one _,Nat.mul_zero _,rfl,rfl⟩

/-- All local operations, the carry-save conversion and the final shift. -/
@[irreducible] def program (n k q d : ℕ) : Box n k 1 1
    (fun x _ => (∑ j, prepare k q d (x 0 j) j.val) >>> (k-d))
    (prepGates n k q + csaGates n k + n) (csaRegs n k) (csaWords n k) (csaDepth n k) := by
  let a := preprocess n k q d
  let b := CSA.convert n k (0 : Fin 1)
  let c : Box n k 1 1 (fun x _ => ∑ j, prepare k q d (x 0 j) j.val)
      (prepGates n k q + csaGates n k) (csaRegs n k) (csaWords n k) (csaDepth n k) :=
    ⟨a.seq b.stage,fun x r i => b.correct (a.run x (splitTape a.r b.stage.r r).1)
      (splitTape a.r b.stage.r r).2 i,congrArg (a.g + ·) b.gates,
      (Nat.zero_add _).trans b.regs,(Nat.zero_add _).trans b.words,(Nat.zero_add _).trans b.depth⟩
  exact c.seq (extract n k d)

/-- A nonempty sum reads the public bias once. -/
theorem prepare_sum {n : ℕ} (q d : ℕ) (x : Words n k) (hn : 0 < n) :
    (∑ j, prepare k q d (x j) j.val) =
      BitVec.ofNat k ((∑ j, (x j).toNat)*factor k q + half k d) := by
  have e : (∑ j : Fin n, if j.val = 0 then BitVec.ofNat k (half k d) else 0) =
      BitVec.ofNat k (half k d) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [Fin.sum_univ_succ]
  unfold prepare
  rw [Finset.sum_add_distrib,e,BitVec.ofNat_add,Finset.sum_mul]
  simp only [← BitVec.natCast_eq_ofNat,Nat.cast_sum]

end Masking.PINIModQ.Compress
