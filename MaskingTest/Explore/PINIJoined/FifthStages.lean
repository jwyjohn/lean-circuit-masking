/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.IntervalPaths

namespace Masking.PINIJoined
open PINIMixed Pipeline PINIModQ

private def trial (n k : ℕ) :=
  let f := (Box.delay n k (0 : Fin 1) 1).stage
  let l := (Box.delay n k (0 : Fin 2) 0).stage.seq f
  let r := (Box.delay n k (1 : Fin 2) 0).stage.seq f
  let c := localStage (n := n) (m := 2) (k := k) 1 0 0
    (fun x j => x 0 j + x 1 j) (fun _ z _ _ _ _ hs p => by
      let u := Pipeline.binary .add hs (p 0) (p 1)
      exact u.give (u.result.cast (fun _ => rfl) (max_self z)))
  ((l.fork r pairIdx rfl).seq (c.seq f)).circuit

#guard (List.range 4).all fun n =>
  let c := trial n 2
  c.size == 4*n && c.regCount == 3*n &&
    c.depth regCost == (if n = 0 then 0 else 2)

end Masking.PINIJoined
