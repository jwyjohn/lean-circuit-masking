/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.FixedLength
import Masking.Explore.PINIJoined.StrongGates
import Masking.Explore.PINIJoined.ShortRefresh
import Masking.Explore.Refresh4.Four

/-!
# Minimum costs for two, four and sixteen operands

Use actual component counts through four shares. At eight shares use
the proved cost functions. Each column displays one attaining path.
-/

namespace Masking.PINIJoined

open PINIMixed PINIConv

#guard (List.range 68).all fun k =>
  let c := seqCircuit (A2BCostAlt.reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)
  c.size == 2 + (if k ≤ 1 then 0 else A2BCostAlt.Reuse.gates k) &&
  c.randCount == (if k ≤ 1 then 1 else 2)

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

private def winners (n k : ℕ) (extra : Bool) (extended : Bool := false) : List (String × String) :=
  let bs := inputs n k ++ if extended then
    [if n < 8 then conv "I" (piniRecB2A n k) else ("I",piniRecB2AGates n k,piniRecB2ARand n k)]
    else []
  let as := outputs n k ++ if extended then
    let trees := if n < 8 then [conv "S" (sparseRecA2B n k),conv "I" (piniRecA2B n k),
      conv "F" (strongSparseA2B n k)] else
        let g := piniRecA2BGates n k
        let w := piniRecA2BRand n k
        let s := g - Direct.leftCount n
        [("S",s,w),("I",g,w),("F",s+n*(n-1),w+n*(n-1)/2)]
    trees ++ if n == 2 then
      [conv "U" (seqCircuit (A2BCostAlt.reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k))]
      else []
    else []
  let ds := additions n k extra
  [1,3,15].map fun m =>
    let direct := ds.map fun (name,g,w) => (name,m*g,m*w)
    let via := bs.flatMap fun (b,g,w) => as.map fun (a,j,v) =>
      (b ++ a, (m+1)*g + m*n + j, (m+1)*w + v)
    let cs := direct ++ via
    (least (cs.map fun c => (c.1,c.2.1)), least (cs.map fun c => (c.1,c.2.2)))

private def table (extra : Bool) :=
  [2,3,4,8].flatMap fun n => [8,16,32,64].map fun k => (n,k,winners n k extra)

private def expected : List (ℕ × ℕ × List (String × String)) := [
  (2,8,[("OG61","OG3"),("OG79","OG5"),("OG187","OG17")]),
  (2,16,[("D100","OG3"),("OG119","OG5"),("OG227","OG17")]),
  (2,32,[("D124","OG3"),("OX161","OG5"),("OX269","OG17")]),
  (2,64,[("D148","OG3"),("OX185","OG5"),("OX293","OG17")]),
  (3,8,[("T175","H24"),("BX416","BX68"),("BX884","BX152")]),
  (3,16,[("T232","T35"),("BX497","BX80"),("BX965","BX164")]),
  (3,32,[("T289","T44"),("BX578","BX92"),("BX1046","BX176")]),
  (3,64,[("T346","T53"),("BX659","BX104"),("BX1127","BX188")]),
  (4,8,[("R316","H48"),("BX863","H144"),("BX1991","BX368")]),
  (4,16,[("R420","F69"),("BX1015","BX176"),("BX2143","BX392")]),
  (4,32,[("R524","F87"),("BX1167","BX200"),("BX2295","BX416")]),
  (4,64,[("R628","F105"),("BX1319","BX224"),("BX2447","BX440")]),
  (8,8,[("D1312","H224"),("D3936","H672"),("D19680","H3360")]),
  (8,16,[("D1744","D336"),("D5232","D1008"),("D26160","D5040")]),
  (8,32,[("D2176","D420"),("D6528","D1260"),("D32640","D6300")]),
  (8,64,[("D2608","D504"),("D7824","D1512"),("BX33959","BX6820")])]

#guard table true == expected
#guard table false == expected.map fun (n,k,row) =>
  (n,k,row.modify 0 fun (g,w) =>
    (if n == 3 || n == 4 then "D" ++ toString (compactGates n k) else g,
     if (n == 3 || n == 4) && k > 8 then "D" ++ toString (prefixAddWords n k) else w))

private def widths (n : ℕ) :=
  (gateStart n (bczGates n + 1), wordStart n (bczRand n)) ::
    [2,3,15].map fun m => (gateWidth n m, wordWidth n m)

#guard widths 2 == [(2,2),(4,6),(2,4),(2,2)]
#guard widths 3 == [(2,2),(10,18),(4,6),(2,2)]
#guard widths 4 == [(2,4),(34,34),(6,6),(4,4)]
#guard widths 8 == [(18,18),(8796093022210,4294967298),(8194,4098),(34,34)]

#guard ([2,3,4,8].flatMap fun n => [8,16,32,64].map fun k => winners n k true true) == [
  [("OU59","OG3"),("OU77","OG5"),("OU185","OG17")],
  [("OU79","OG3"),("OU97","OG5"),("OU205","OG17")],
  [("OU96","OG3"),("OU114","OG5"),("OU222","OG17")],
  [("OU112","OG3"),("OU130","OG5"),("OU238","OG17")],
  [("T175","H24"),("BS406","BS64"),("BS874","BS148")],
  [("T232","T35"),("BS487","BS76"),("BS955","BS160")],
  [("T289","T44"),("BS568","BS88"),("BS1036","BS172")],
  [("T346","T53"),("BS649","BS100"),("BS1117","BS184")],
  [("R316","H48"),("BS843","H144"),("BS1971","BS360")],
  [("R420","F69"),("BS995","BS168"),("BS2123","BS384")],
  [("R524","F87"),("BS1147","BS192"),("BS2275","BS408")],
  [("R628","F105"),("BS1299","BS216"),("BS2427","BS432")],
  [("D1312","H224"),("D3936","H672"),("D19680","H3360")],
  [("D1744","D336"),("D5232","D1008"),("D26160","D5040")],
  [("D2176","D420"),("D6528","D1260"),("D32640","D6300")],
  [("D2608","D504"),("D7824","D1512"),("BS33859","BS6776")]]

end Masking.PINIJoined
