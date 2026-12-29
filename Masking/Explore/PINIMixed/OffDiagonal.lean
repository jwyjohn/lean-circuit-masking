/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Adjacent
public import Masking.Explore.PINIMixed.RobustPrefix

/-!
# Word products with disjoint operands

Keep the off-diagonal entries of HPC2. Each row starts its XOR with
the first such entry. The original row condition covers all the
remaining signals. A zero diagonal gives the ordinary product.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Product

open HPC2
variable {m n k d : ℕ}

/-- The columns of a row other than its diagonal, in program order. -/
def column (i : Fin (m+1)) (j : Fin m) := Equiv.swap 0 i j.succ

/-- A column never selects the omitted diagonal entry. -/
theorem column_ne (i : Fin (m+1)) (j : Fin m) : i ≠ column i j := by
  have h : Equiv.swap 0 i 0 = i := Equiv.swap_apply_left _ _
  exact fun eq => Fin.succ_ne_zero j ((Equiv.swap 0 i).injective (eq.symm.trans h.symm))

/-- The stable row output of the product with its diagonal omitted. -/
def off (x : Data (m+1) k (Fin 2)) (a : Tape k (pairs (m+1))) (i : Fin (m+1)) :=
  xorSum (fun j => entry x a i (column i j))

/-- Zero diagonal entries do not affect the product. -/
theorem off_total (x : Data (m+1) k (Fin 2)) (a : Tape k (pairs (m+1)))
    (h : ∀ i, x 0 i &&& x 1 i = 0) :
    xorSum (off x a) = xorSum (x 0) &&& xorSum (x 1) := by
  rw [← total x a]
  apply congrArg xorSum
  funext i
  rw [← xorSum_comp_equiv (entry x a i) (Equiv.swap 0 i), xorSum_succ,
    Function.comp_apply, Equiv.swap_apply_left,entry,dite_eq_left rfl,h]
  exact BitVec.zero_xor.symm

/-- The first operand needs one register and a complement per row.
The initial cross product needs no accumulation gate. -/
def offRow {C : Context k} (A : Args (m+2) C d) {p : Block C} (i : Fin (m+2))
    (x : ∀ l j, Pin p (fun u => A.x u l j) d (A.s j))
    (r : ∀ j, Pin p (fun u => A.a u j) 0 (fun u v => A.a u j = A.a v j)) :
    Step p (1 + 9 * (m+1)) (1 + 4 * (m+1)) (fun b =>
      Pin b (fun u => off (A.x u) (A.a u) i) (d+2) (A.rel (.out i))) := by
  have hd := A.depth
  have hs : Safe C (A.s i) := (A.safe (.out i)).weaken fun _ _ e => e.1
  let a := reg (x 0 i) (by omega)
  let ai := a.result.use (T := A.s i) (x 0 i).same
  let na := inv hs ai
  let pre := a.follow na
  let f := fun u j => entry (A.x u) (A.a u) i (column i j)
  let cols := tabulate (f := fun j u => f u j) (s := fun _ => A.rel (.out i))
    pre.next 8 4 (d+2) fun _ keep j =>
      cross A i (column i j) (column_ne i j) (keep (na.keep ai)) (keep na.result)
        (keep (pre.keep (x 1 (column i j)))) (keep (pre.keep (r (slot i _ (column_ne i j)))))
  let sum := foldXor (A.safe (.out i)) (cols.result 0)
    (fun u j => f u j.succ) (fun j => cols.result j.succ)
  let z := pre.follow (cols.follow sum)
  exact (z.cost (a := 1+9*(m+1)) (b := 1+4*(m+1)) (by omega) (by omega)).give
    (z.result.cast (fun _ => (xorSum_succ _).symm) rfl)

/-- The off-diagonal stage inherits the common permutation of the full product. -/
def offStage (n k : ℕ) (hn : 2 ≤ n) : Stage n k (Fin 2) (Fin 1) := by
  match n with
  | 0 | 1 => omega
  | m+2 =>
    refine {
      toModel := { model (m+2) k with
        g := (m+2) * (1+9*(m+1))
        q := (m+2) * (1+4*(m+1))
        run := fun x a _ => off x a }
      sim := simulate (m+2) k
      build := ?_ }
    intro C p d x a s hd inputs tape safe
    let A : Args (m+2) C d := ⟨x,a,s,hd,safe⟩
    let t := tabulate (f := fun i u => off (x u) (a u) i)
      (s := fun i => A.rel (.out i)) p (1+9*(m+1)) (1+4*(m+1)) (d+2)
      fun _ keep i => offRow A i (fun l j => keep (inputs l j)) (fun j => keep (tape j))
    exact t.give fun _ => t.result

/-- Exact resources for the specialized product. -/
theorem off_cost (hn : 2 ≤ n) :
    (offStage n k hn).g = n * (1+9*(n-1)) ∧
    (offStage n k hn).q = n * (1+4*(n-1)) ∧
    (offStage n k hn).r = pairs n ∧ (offStage n k hn).d = 2 := by
  match n with
  | 0 | 1 => omega
  | _+2 => exact ⟨rfl,rfl,rfl,rfl⟩

/-- The specialized stage computes AND on operands with disjoint supports. -/
theorem off_correct (hn : 2 ≤ n) (x : Data n k (Fin 2))
    (a : Tape k (offStage n k hn).r) (h : ∀ i, x 0 i &&& x 1 i = 0) :
    xorSum ((offStage n k hn).run x a 0) = xorSum (x 0) &&& xorSum (x 1) := by
  match n with
  | 0 | 1 => omega
  | _+2 => exact off_total x a h

/-- A repeated run agrees on every HPC2 condition. -/
theorem model_refl (n k : ℕ) : (stage n k).Reflexive := by
  rintro (i | ⟨i,j,h,t⟩) x a
  · exact fun _ => rfl
  · cases t <;> rfl

/-- The off-diagonal conditions also hold under the identity coupling. -/
theorem off_refl (hn : 2 ≤ n) : (offStage n k hn).Reflexive := by
  match n with
  | 0 | 1 => omega
  | m+2 => exact model_refl (m+2) k

end Masking.PINIMixed.Pipeline.Product
