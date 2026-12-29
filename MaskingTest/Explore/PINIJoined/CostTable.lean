/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.FixedLength
import Masking.Explore.PINIJoined.ShortRefresh
import Masking.Explore.Refresh4.Four

/-!
# Minimum costs for two, four and sixteen operands

Use actual component counts through four shares. At eight shares use
the proved cost functions. Each column displays one attaining path.
-/

namespace Masking.PINIJoined

open PINIMixed PINIConv

private abbrev Cost := String × ℕ × ℕ

private def conv {n k : ℕ} (name : String) (c : ConvCircuit n k) : Cost :=
  (name, c.size, c.randCount)

private def addition {n k : ℕ} (name : String) (c : AddCircuit n k) : Cost :=
  (name, c.size, c.randCount)

private def inputs (n k : ℕ) : List Cost :=
  let two := if n == 2 then [conv "O" (oneWordB2A k), conv "G" (goubinB2AOneRand k),
    conv "E" (evenB2A k)] else []
  if n < 8 then two ++ [conv "B" (bczB2A n k), conv "C" (coronB2A n k),
    conv "K" (ksB2A n k), conv "R" (recB2A n k), conv "X" (xorRecB2A n k)]
  else [("B", bczGates n + 1, bczRand n), ("C", coronGates n + 1, coronRand n),
    ("K", ksB2AGates n k + 1, ksB2ARand n k), ("R", recB2AGates n k, recB2ARand n k),
    ("X", (xorRefreshAdder k).b2aGates n, recB2ARand n k)]

private def outputs (n k : ℕ) : List Cost :=
  let two := if n == 2 then [conv "G" (goubinA2BOneRand k), conv "E" (evenA2B k),
    conv "L" (logA2B k)] else []
  if n < 8 then two ++ [conv "X" (xorRecA2B n k), conv "R" (recA2B n k),
    conv "K" (ksCgvA2B n k), conv "A" (cgvA2B n k)]
  else [("X", Rec.treeSum (xorRefreshAdder k).nodeGates n, recA2BRand n k),
    ("R", recA2BGates n k, recA2BRand n k), ("K", ksCgvGates n k + 1, ksCgvRand n k),
    ("A", cgvA2BGates n k + 1, cgvA2BRand n k)]

private def additions (n k : ℕ) (extra : Bool) : List Cost :=
  let short := if !extra then [] else match n with
    | 3 => [addition "T" (compactAfter (refreshThree k)
        (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (refreshThree_buildOk k)))]
    | 4 => [addition "R" (compactAfter (ringRefresh 4 k)
        (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ringRefresh_four_buildOk k))),
        addition "F" (compactAfter (fourRefresh k)
        (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k)))]
    | _ => []
  if n < 8 then short ++ [addition "D" (compactAdd n k), addition "H" (carryAdd n k),
    addition "P" (ksPiniAdd n k)]
  else [("D", compactGates n k, prefixAddWords n k),
    ("H", n^2 + 3*n^2*(k-1), k*(n*(n-1)/2)), ("P", ksPiniGates n k, prefixAddWords n k)]

private def least (cs : List (String × ℕ)) : String :=
  let p := cs.foldl (fun a b => if b.2 < a.2 then b else a) cs.head!
  p.1 ++ toString p.2

private def winners (n k : ℕ) (extra : Bool) : List (String × String) :=
  let bs := inputs n k
  let as := outputs n k
  let ds := additions n k extra
  [1,3,15].map fun m =>
    let direct := ds.map fun (name,g,w) => (name,m*g,m*w)
    let via := bs.flatMap fun (b,g,w) => as.map fun (a,j,v) =>
      (b ++ a, (m+1)*g + m*n + j, (m+1)*w + v)
    let cs := direct ++ via
    (least (cs.map fun c => (c.1,c.2.1)), least (cs.map fun c => (c.1,c.2.2)))

private def table (extra : Bool) :=
  [2,3,4,8].flatMap fun n => [8,16,32,64].map fun k => (n,k,winners n k extra)

#eval table false
#eval table true
#eval [2,3,4,8].map fun n =>
  (n, gateStart n (bczGates n + 1), wordStart n (bczRand n),
    [2,3,15].map fun m => (gateWidth n m, wordWidth n m))

end Masking.PINIJoined
