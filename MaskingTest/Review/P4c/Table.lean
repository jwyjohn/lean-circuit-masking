/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.FixedLength
import Masking.Explore.PINIJoined.ShortRefresh
import Masking.Explore.Refresh4.Four

/-! # Check the values and the named minimizers in the cost table -/

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

namespace MaskingTest.Review.P4c

example (k : ℕ) :
    ((bczB2A 8 k).size, (bczB2A 8 k).randCount) = (1830,374) ∧
    ((coronB2A 8 k).size, (coronB2A 8 k).randCount) = (2560,740) := by
  rw [bczB2A_size, bczB2A_randCount, coronB2A_size, coronB2A_randCount]
  decide

private abbrev Entry := String × ℕ × ℕ
private abbrev Result := String × ℕ × String × ℕ

private def count {n k arity : ℕ} (label : String)
    (c : MaskedCircuit (wordSignature k) (Fin arity) (Fin 1) n n) : Entry :=
  (label, c.size, c.randCount)

private def short (n k : ℕ) : List Entry :=
  match n with
  | 3 => [count "T" (compactAfter (refreshThree k)
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (refreshThree_buildOk k)))]
  | 4 => [count "F" (compactAfter (fourRefresh k)
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k))),
      count "R" (compactAfter (ringRefresh 4 k)
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ringRefresh_four_buildOk k)))]
  | _ => []

private def wins (ps : List Entry) (claim : Result) : Bool :=
  let (b,g,a,w) := claim
  ps.any (fun (name,x,_) => name == b && x == g) &&
    ps.any (fun (name,_,y) => name == a && y == w) &&
    ps.all (fun (_,x,y) => g ≤ x && w ≤ y)

private def ordinary (claim : Result) : Result :=
  let (b,g,a,w) := claim
  let x := if b == "T" then ("D",g+2) else if b == "R" then ("D",g+4) else (b,g)
  let y := if a == "T" then ("D",w+1) else if a == "F" then ("D",w+3) else (a,w)
  (x.1,x.2,y)

private def checkRow (n k : ℕ) (two four sixteen : Result) : Bool :=
  let fixed := if n == 8 then [("C",2560,740), ("B",1830,374)] else
    [count "C" (coronB2A n k), count "B" (bczB2A n k)]
  let bs := fixed ++ [count "K" (ksB2A n k), count "R" (recB2A n k),
      count "X" (xorRecB2A n k)] ++
    if n == 2 then [count "E" (evenB2A k), count "G" (goubinB2AOneRand k),
      count "O" (oneWordB2A k)] else []
  let as := [count "A" (cgvA2B n k), count "K" (ksCgvA2B n k),
      count "R" (recA2B n k), count "X" (xorRecA2B n k)] ++
    if n == 2 then [count "L" (logA2B k), count "E" (evenA2B k),
      count "G" (goubinA2BOneRand k)] else []
  let ds := [count "P" (ksPiniAdd n k), count "H" (carryAdd n k), count "D" (compactAdd n k)]
  let extra := short n k
  let c := addGadget n k
  [(1,two), (3,four), (15,sixteen)].all fun (m,claim) =>
    let repeatCost (l : List Entry) := l.map fun (id,g,w) => (id,m*g,m*w)
    let paths := as.flatMap fun (a,x,y) => bs.map fun (b,g,w) =>
      (b ++ a, g + m * (g + c.size) + x, w + m * (w + c.randCount) + y)
    let base := paths ++ repeatCost ds
    wins (base ++ repeatCost extra) claim && wins base (ordinary claim)

#guard checkRow 2 8 ("OG",61,"OG",3) ("OG",79,"OG",5) ("OG",187,"OG",17)
#guard checkRow 2 16 ("D",100,"OG",3) ("OG",119,"OG",5) ("OG",227,"OG",17)
#guard checkRow 2 32 ("D",124,"OG",3) ("OX",161,"OG",5) ("OX",269,"OG",17)
#guard checkRow 2 64 ("D",148,"OG",3) ("OX",185,"OG",5) ("OX",293,"OG",17)
#guard checkRow 3 8 ("T",175,"H",24) ("BX",416,"BX",68) ("BX",884,"BX",152)
#guard checkRow 3 16 ("T",232,"T",35) ("BX",497,"BX",80) ("BX",965,"BX",164)
#guard checkRow 3 32 ("T",289,"T",44) ("BX",578,"BX",92) ("BX",1046,"BX",176)
#guard checkRow 3 64 ("T",346,"T",53) ("BX",659,"BX",104) ("BX",1127,"BX",188)
#guard checkRow 4 8 ("R",316,"H",48) ("BX",863,"H",144) ("BX",1991,"BX",368)
#guard checkRow 4 16 ("R",420,"F",69) ("BX",1015,"BX",176) ("BX",2143,"BX",392)
#guard checkRow 4 32 ("R",524,"F",87) ("BX",1167,"BX",200) ("BX",2295,"BX",416)
#guard checkRow 4 64 ("R",628,"F",105) ("BX",1319,"BX",224) ("BX",2447,"BX",440)
#guard checkRow 8 8 ("D",1312,"H",224) ("D",3936,"H",672) ("D",19680,"H",3360)
#guard checkRow 8 16 ("D",1744,"D",336) ("D",5232,"D",1008) ("D",26160,"D",5040)
#guard checkRow 8 32 ("D",2176,"D",420) ("D",6528,"D",1260) ("D",32640,"D",6300)
#guard checkRow 8 64 ("D",2608,"D",504) ("D",7824,"D",1512) ("BX",33959,"BX",6820)

private def thresholds (n : ℕ) :=
  (gateStart n (bczGates n + 1), wordStart n (bczRand n)) ::
    [2,3,15].map fun m => (gateWidth n m, wordWidth n m)

#guard thresholds 2 == [(2,2),(4,6),(2,4),(2,2)]
#guard thresholds 3 == [(2,2),(10,18),(4,6),(2,2)]
#guard thresholds 4 == [(2,4),(34,34),(6,6),(4,4)]
#guard thresholds 8 == [(18,18),(8796093022210,4294967298),(8194,4098),(34,34)]

end MaskingTest.Review.P4c
