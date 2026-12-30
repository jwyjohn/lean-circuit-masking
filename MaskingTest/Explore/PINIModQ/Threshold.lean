/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Threshold

namespace Masking.PINIModQ

#guard (lo 3329, hi 3329) == (833, 2497)
#guard [832,833,2496,2497].map (decodeBit 3329) == [0,1,1,0]

private def thresholds (q k : ℕ) : Bool :=
  (List.range q).all fun x =>
    let bit := decodeBit q x
    bit == (if lo q ≤ x ∧ x < hi q then 1 else 0) &&
      (intervalWord q (BitVec.ofNat k x)).toNat == bit &&
      decide (lo q + (q-hi q) ≤ (x + (q-hi q)) % q) == (bit == 1)

#guard thresholds 3329 13
#guard (List.range 7).all fun d =>
  (List.range (2^d)).all fun i => thresholds (i+1) (d+1)
#guard (List.range 7).all fun d =>
  (List.range (2^d+1)).all fun c => (List.range (2^(d+1))).all fun x =>
    ((high (BitVec.ofNat (d+1) x + bias (d+1) c)).toNat ==
      (if c ≤ x then 1 else 0)) == decide (x < 2^d+c)

end Masking.PINIModQ
