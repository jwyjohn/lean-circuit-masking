/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.BitProgram
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIModQ

private def testDecode (n k q : ℕ) : Bool :=
  let c := decodeQ n k q
  let run (x : Fin n → Fin q) (b : ℕ) :=
    let row := FastCheck.execute c (wordInterp k)
      (fun _ j => BitVec.ofNat k (x j).val) (fun j => BitVec.ofNat k (b*(j.val+1)))
    (xorSum fun j => row.read (c.out 0 j)).toNat == decodeBit q ((∑ j, (x j).val) % q)
  [0,1,3].all fun b => decide (∀ x, run x b)

#guard testDecode 2 3 3
#guard testDecode 2 4 5
#guard (List.range 5).all fun n => testDecode n 3 4
#guard fastIsPINI (geConst 2 2 1) 1
#guard fastIsSNI (geConst 2 2 1) 1
#guard fastIsPINI (decodeQ 2 1 1) 1

#guard (List.range 5).all fun c =>
  (List.range 8).all fun a => (List.range 8).all fun b =>
    let d := geConst 2 3 c
    let row := FastCheck.execute d (wordInterp 3)
      (fun _ => ![BitVec.ofNat 3 a, BitVec.ofNat 3 b]) (fun j => BitVec.ofNat 3 (j.val+1))
    ((xorSum fun j => row.read (d.out 0 j)).toNat ==
      (if c ≤ (a ^^^ b) then 1 else 0)) == decide ((a ^^^ b) < 4+c)

end Masking.PINIModQ
