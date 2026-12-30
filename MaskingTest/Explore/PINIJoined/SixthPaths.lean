/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.PathInstances
import Masking.Explore.PINIMixed.RobustCsaB2A
import Masking.Explore.PINIJoined.ManyComparisons

namespace Masking.PINIJoined
open PINIMixed Pipeline

#guard (List.range 3).all fun n =>
  let c := Path.word (CSA.reverse n 2) (CSA.convert n 2 (0 : Fin 1)).stage
  c.size == 2*csaMaskGates n 2 + n + csaGates n 2 &&
  c.regCount == 2*csaMaskRegs n 2 + csaRegs n 2 &&
  c.randCount == 2*csaMaskWords n 2 + csaWords n 2

private def families : List RegTree := [.full,.interval,.carry]

#guard families.all fun i => families.all fun j => [0,1,2].all fun n => [0,2].all fun m =>
  let c := i.path j n 2 m
  let p := i.total j n 2 m
  c.size == p.gates && c.regCount == p.regs && c.randCount == p.words &&
    (n == 2 || c.depth regCost == p.stages)

example (n k m : ℕ) :
    CompiledMany (RegTree.carry.path .carry n k m) (RegTree.carry.total .carry n k m) :=
  (compiled_sums .carry .carry n k m).1

end Masking.PINIJoined
