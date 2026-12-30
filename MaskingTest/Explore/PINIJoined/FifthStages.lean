/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.PathInstances

namespace Masking.PINIJoined
open PINIMixed Pipeline PINIModQ

private def trial (n k : ℕ) :=
  let f := (Box.delay n k (0 : Fin 1) 1).stage
  Path.word f f

#guard (List.range 4).all fun n =>
  let c := trial n 2
  c.size == 4*n && c.regCount == 3*n &&
    c.depth regCost == (if n = 0 then 0 else 2)

#guard (List.range 3).all fun n =>
  let c := Path.word (MaskedSum.intervalConversion n 2)
    (Interval.convert n 2 (0 : Fin 1)).box.stage
  let p := registeredBudget (robustRecB2A n 2) (robustRecA2B n 2)
  let a := intervalSum n 3 3
  let u := residueBudget (robustRecA2BQ n 3 3) 3
  c.size == p.gates && c.regCount == p.regs && c.randCount == p.words &&
    a.size == u.gates && a.regCount == u.regs && a.randCount == u.words

example (n k : ℕ) : ∃ c : SumCircuit n k,
    Compiled c (registeredBudget (robustRecB2A n k) (robustKsA2B n k)) := by
  obtain ⟨c,h,_⟩ := (compiled_paths (n := n) (k := k) (.inl rfl) (.inr rfl)).2
  exact ⟨c,h⟩

end Masking.PINIJoined
