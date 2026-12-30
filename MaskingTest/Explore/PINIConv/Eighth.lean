import Masking

open Masking

namespace Masking.PINIConv

open PINIMixed

example {k n g : ℕ} (p : Cslib.Circuits.Program (wordSignature k) n g)
    (w : Cslib.Circuits.Wire n g) :
    (p.wireSupport w).card ≤ 2 ^ p.wireDepths w :=
  wireSupport_card_le_pow_depth p w

example {k n g : ℕ} (p : Cslib.Circuits.Program (wordSignature k) n g)
    (w : Cslib.Circuits.Wire n g) :
    Nat.clog 2 (p.wireSupport w).card ≤ p.wireDepths w :=
  clog_wireSupport_card_le_depth p w

example {nI nO k m : ℕ} {ι κ : Type*} [Fintype κ]
    (c : MaskedCircuit (wordSignature k) ι κ nI nO) (o : κ) (j : Fin nO)
    (w : Cslib.Circuits.Wire c.inputCount c.size)
    (hout : c.out o j = some w) (hm : m ≤ (c.program.wireSupport w).card) :
    Nat.clog 2 m ≤ c.depth (fun _ => 1) :=
  depth_ge_clog_of_output_support c o j w hout hm

example (n k : ℕ) :
    (strongCsaA2B n k).WellFormed ∧
      (strongCsaA2B n k).Complete :=
  strongCsaA2B_valid n k

example (n k : ℕ) :
    IsSNI ((strongCsaB2A n k).toGadget (wordInterp k)) (n - 1) :=
  strongCsaB2A_isSNI n k

example (n k : ℕ) :
    IsPINI ((erasedCsaB2A n k).toGadget (wordInterp k)) n :=
  erasedCsaB2A_isPINI n k n

example (n k : ℕ) (hn : 2 ≤ n) :
    IsSNI ((pairRecB2A n k).toGadget (wordInterp k)) 1 :=
  pairRecB2A_isSNI_one n k hn

example (k t : ℕ) (hk : 1 ≤ k) :
    IsSNI ((pairRecB2A 2 k).toGadget (wordInterp k)) t ↔ t < 2 :=
  pairRecB2A_two_orders k t hk

#guard fastIsPINI (erasedCsaA2B 2 2) 1 = true
#guard fastIsSNI (erasedCsaA2B 2 2) 1 = false
#guard fastIsSNI (strongCsaA2B 2 2) 1 = true

end Masking.PINIConv
