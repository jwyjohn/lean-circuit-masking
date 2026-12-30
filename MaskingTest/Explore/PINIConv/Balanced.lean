/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.SparseA2B

/-!
# All possible root splits on small positive blocks
-/

namespace Masking.PINIConv

open Rec Direct

private def leastSplit (g : ℕ → ℕ → ℕ) (n : ℕ) : Bool :=
  let f := fun i => g (i-i/2) (i/2)
  (List.range (n-1)).all fun i =>
    let a := i+1
    let b := n-a
    treeSum f n ≤ treeSum f a + treeSum f b + g a b

#guard [0, 1, 3, 4, 8, 32].all fun k => (List.range 15).all fun n =>
  leastSplit (fun a b => (dense k).gates (a+b)) n &&
  leastSplit (fun a b => Direct.words k (a+b)) n &&
  leastSplit (fun a b => (dense k).gates (a+b) - a) n

#guard [0, 3, 8, 32].all fun k =>
  (sparseRecA2B 3 k).size == treeSum (fun i => (dense k).gates i - (i-i/2)) 3 + 1

end Masking.PINIConv
