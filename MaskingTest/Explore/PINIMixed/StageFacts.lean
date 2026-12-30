/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisteredRefresh
import Masking.Explore.PINIMixed.StageOps

/-! Check zero shares and the condition for matching complete refreshed vectors. -/

namespace MaskingTest.PINIMixed.StageFacts
open Masking Masking.PINIMixed Pipeline Recombine

#guard
  let f := (Box.delay 0 3 (0 : Fin 1) 4).stage
  (f.g,f.q,f.r,f.d,f.circuit.depth regCost) == (0,0,0,4,0)

#guard ∀ x y : Fin 2 → BitVec 1, ∀ S : Finset (Fin 2),
  (∃ a b : Tape 1 (Product.pairs 2), (∀ i ∈ S, matrix a i = matrix b i) ∧
    fresh x a = fresh y b) ↔ (∀ i ∈ S, x i = y i) ∧ xorSum x = xorSum y

end MaskingTest.PINIMixed.StageFacts
