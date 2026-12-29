/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.WordPrivacy

/-!
# Counts on unrestricted word tuples
-/

namespace Masking.PINIModQ

private def counts (s : BitVec 3) (canonical : Bool) : ℕ × ℕ :=
  let rows := (List.finRange 8).product (List.finRange 8)
  let fibre := rows.filter fun (a, b) =>
    (!canonical || (a < 3 && b < 3)) &&
      (residueEncoding 2 3 3).decode ![BitVec.ofFin a, BitVec.ofFin b] == s
  (fibre.length, (fibre.filter fun p => p.1 == 0).length)

#guard counts 0 false == (21, 3)
#guard counts 1 false == (22, 3)
#guard [0, 1, 2].all fun s => counts s true == (3, 1)

example (n : ℕ) : ¬ (residueEncoding (n + 2) 13 3329).IsPrivate (n + 1) := by
  rw [residueEncoding_private_iff n (by decide)]
  decide

example (n : ℕ) : ¬ (residueEncoding (n + 2) 24 8380417).IsPrivate (n + 1) := by
  rw [residueEncoding_private_iff n (by decide)]
  decide

example (n : ℕ) : IsProbingSecure ((a2bQ (n + 2) 3 4).toGadget (wordInterp 3))
    (residueEncoding (n + 2) 3 4) (n + 1) := by
  rw [a2bQ_probing_iff n (by decide)]
  decide

example (n : ℕ) : ¬ IsProbingSecure ((a2bQ (n + 2) 3 3).toGadget (wordInterp 3))
    (residueEncoding (n + 2) 3 3) (n + 1) := by
  rw [a2bQ_probing_iff n (by decide)]
  decide

end Masking.PINIModQ
