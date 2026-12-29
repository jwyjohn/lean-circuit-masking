/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.MaskedSum

/-!
# Circuit for the masked sum and recombination

One local zero per input row gives the arithmetic masks at the incoming
depth. Each negated mask passes through its own delay line.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.MaskedSum

open Product Recombine
variable {n k : ℕ} (F : Stage (n+1) k (Fin 2) (Fin 1))

/-- Emit the masked sum, refresh registers, final XOR and parallel mask outputs. -/
def build : (model F).Build := by
  intro C p d x a s hd inputs tape safe
  change d + (F.d+1) ≤ C.limit at hd
  let t := fun u => unpack F (a u)
  let scope := fun i u v => s i u v ∧ mask (t u).1 i = mask (t v).1 i
  let full := fun (l : Label F) u v =>
    s ((model F).need l) u v ∧ view F l (x u) (t u) (x v) (t v)
  have hs (i) : Safe C (scope i) := (safe (.inr i)).weaken fun _ _ h => ⟨h.1,h.2.1⟩
  let zeros := tabulate (f := fun _ _ => 0) (s := scope) p 1 0 d fun _ keep i => by
    let v := (keep (inputs 0 i)).use (T := scope i) fun _ _ h => h.1
    let b := binary .xor (hs i) v v
    exact b.give (b.result.cast (fun _ => BitVec.xor_self) (max_self _))
  let z := zeros.cost (a := n+1) (b := 0) (Nat.mul_one _) (Nat.mul_zero _)
  let raw : ∀ i : Fin n, Pin z.next (fun u => (t u).1 i) 0 (scope i.succ) :=
    fun i => (z.keep (tape (i.castAdd (F.r+pairs (n+1))))).use fun _ _ h => h.2
  let bind := tabulate (f := fun i u => (t u).1 i) (s := fun i => scope i.succ)
    z.next 1 0 d fun _ keep i => by
      let b := binary .xor (hs i.succ) (keep (z.result i.succ)) (keep (raw i))
      exact b.give (b.result.cast (fun _ => BitVec.zero_xor) (max_eq_left (Nat.zero_le _)))
  let b := bind.cost (a := n) (b := 0) (Nat.mul_one _) (Nat.mul_zero _)
  let y := fun u => input (x u) (t u).1
  let m : ∀ j, Pin b.next (fun u => mask (t u).1 j) d (scope j) :=
    Fin.cases (b.keep (z.result 0)) b.result
  let args : ∀ i j, Pin b.next (fun u => y u i j) d (scope j) :=
    Fin.cases (fun j => (b.keep (z.keep (inputs 0 j))).use fun _ _ h => h.1)
      (fun i => by rw [Subsingleton.elim i 0]; exact m)
  let inner := F.build b.next d y (fun u => (t u).2.1) scope (by omega) args
    (fun j => b.keep (z.keep (tape (Fin.natAdd n (j.castAdd (pairs (n+1)))))))
    (fun l => (safe (.inl (.inl l))).weaken fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  let endSum := finish (fun u => acc F (x u) (t u)) (fun u => (t u).2.2)
    (fun i => full (.inl (.inr i)))
    (fun i => (inner.result 0 i).use fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩)
    (fun j => inner.keep (b.keep (z.keep (tape (Fin.natAdd n (Fin.natAdd F.r j))))))
    (fun i => safe (.inl (.inr i))) (fun _ _ _ h => h.2.2.2) (by omega)
    (S := full (.inr 0)) (safe (.inr 0)) (fun _ _ h => h.2.2 rfl)
  let tail := tabulate (f := fun i u => -((t u).1 i)) (s := fun i => scope i.succ)
    endSum.next (1+(F.d+1)) (F.d+1) (d+(F.d+1)) fun _ keep i => by
      let v := binary .sub (hs i.succ)
        (keep (endSum.keep (inner.keep (b.keep (z.result i.succ)))))
        (keep (endSum.keep (inner.keep (b.result i))))
      let w := v.result.cast (f' := fun u => -((t u).1 i))
        (fun _ => zero_sub _) (max_self _)
      exact (v.follow (delayPin w _ hd)).cost rfl (Nat.zero_add _)
  let all := (((z.follow b).follow inner).follow endSum).follow tail
  refine all.give (fun _ i => ?_)
  cases i using Fin.cases with
  | zero => exact tail.keep (endSum.result.cast (fun _ => rfl) (Nat.add_assoc ..))
  | succ i => exact (tail.result i).use fun _ _ h => ⟨h.1,h.2.1⟩

/-- A secure Boolean to arithmetic stage from an inner addition. -/
def stage (hf : Adds F) : Stage (n+1) k (Fin 1) (Fin 1) :=
  ⟨model F,simulate F hf,build F⟩

end Masking.PINIMixed.Pipeline.MaskedSum
