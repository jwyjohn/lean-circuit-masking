/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.LocalResidues
public import Masking.Explore.PINIModQ.DecodeCosts

/-!
# Decryption paths with and without registers

Both paths use the same column operations. The final A2B and interval
test supply the entire random tape. The word equation holds without
any input bound.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv PINIModQ Pipeline Prefix ResidueFold

variable {n k m q : ℕ}

/-- Local additions followed by the ordinary decoder. -/
def decodeSum (n k q m : ℕ) :=
  let s := stage n k q m
  seqCircuit (decodeQ n k q) (eraseRegisters s.circuit) (eraseRegisters_valid _ s.valid).1

/-- Local additions followed by the registered decoder. -/
def registeredDecodeSum (n k q m : ℕ) : ManyCircuit n k (m+1) :=
  ((stage n k q m).seq (RegBit.decoder n k q).stage).circuit

/-- The exact ordinary and registered budgets and security at all orders. -/
theorem decode_budgets (n k q m : ℕ) :
    let c := decodeSum n k q m
    c.WellFormed ∧ c.Complete ∧ c.size = m*(n*8)+(decodeQ n k q).size ∧
    c.randCount = recA2BQRand n k + (6*ksRounds k-1)*(n*(n-1)/2) ∧
    (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
    CompiledMany (registeredDecodeSum n k q m)
      ⟨m*(n*8)+(intervalQGates n k + (2*addGates n k + 8*n)),
       intervalQRegs n k + 2*addRegs n k,intervalQWords n k + 2*addWords n k,
       if n = 0 then 0 else Nat.clog 2 n * RegSum.depth k + addDepth k⟩ := by
  let L := block n k q m id
  let s := L.stage
  let A := RegBit.decoder n k q
  have v := eraseRegisters_valid _ s.valid
  obtain ⟨g,b,w,_⟩ := s.cost_exact
  obtain ⟨eg,ew⟩ := eraseRegisters_cost s.circuit rfl
  have eq : (eraseRegisters s.circuit).size = m*(n*8) := by
    rw [b,show s.q = 0 from L.regs,Nat.add_zero,g] at eg
    exact eg.trans L.gates
  have er : (eraseRegisters s.circuit).randCount = 0 := ew.trans (w.trans L.words)
  refine ⟨seqCircuit_wellFormed (decodeQ n k q) _ v.1 (decodeQ_valid n k q).1,
    seqCircuit_complete (decodeQ n k q) _ v.1 v.2,
    congrArg (· + (decodeQ n k q).size) eq,?_,?_,?_⟩
  · change (eraseRegisters s.circuit).randCount + (decodeQ n k q).randCount = _
    rw [er,Nat.zero_add,(decodeQ_cost n k q).2]
  · exact fun t => seqCircuit_isPINI _ (readsRands_of_complete (decodeQ_valid n k q).2)
      (decodeQ_isPINI n k q t) (eraseRegisters_isPINI (s.secure t))
  have h := compiled_stage (L.stage.seq A.stage)
  change CompiledMany _ ⟨L.stage.g+A.stage.g,L.stage.q+A.stage.q,L.stage.r+A.stage.r,
    if n = 0 then 0 else L.stage.d+A.stage.d⟩ at h
  rw [L.gates,L.regs,L.words,L.depth,A.gates,A.regs,A.words,A.depth,
    Nat.zero_add,Nat.zero_add,Nat.zero_add] at h
  exact h

/-- Arithmetic expression for the output, including the empty sharing. -/
def residueResult (q : ℕ) (z : Fin n → BitVec k) : BitVec k :=
  if n = 0 then 0 else intervalWord q (treeValue q (List.ofFn z))

/-- Unconditional scalar value of the ordinary decoder. -/
theorem decoder_value (n k q : ℕ) (x : Data n k (Fin 1))
    (r : Tape k (decodeQ n k q).randCount) (i : Fin 1) :
    xorSum (((decodeQ n k q).toGadget (wordInterp k)).output x r i) = residueResult q (x 0) := by
  by_cases h : n = 0
  · subst n
    simp [residueResult]
  revert r
  rw [decodeQ,ite_eq_right h,residueResult,ite_eq_right h]
  intro r
  rw [seq_output]
  let t := seqRand (intervalQ n k q) (recA2BQ n k q) r
  let y := ((recA2BQ n k q).toGadget (wordInterp k)).output x t.1
  have e : xorSum (y 0) = treeValue q (List.ofFn (x 0)) := recA2BQ_raw n k q x t.1 0
  have f : xorSum (((intervalQ n k q).toGadget (wordInterp k)).output y t.2 i) =
      intervalWord q (xorSum (y 0)) :=
    (intervalQ_cert n k q).value y t.2 i (Nat.pos_of_ne_zero h)
  rw [e] at f
  exact f

private theorem seq_many (b : MaskedCircuit (wordSignature k) (Fin (m+1)) (Fin 1) n n)
    (a : Rec.Circuit n k) (h : b.WellFormed) (x : Data n k (Fin (m+1)))
    (r : Tape k (seqCircuit a b h).randCount) (i : Fin 1) :
    ((seqCircuit a b h).toGadget (wordInterp k)).output x r i =
      (a.toGadget (wordInterp k)).output
        ((b.toGadget (wordInterp k)).output x (seqRand a b r).1) (seqRand a b r).2 i :=
  funext fun j => seqMap_wire (c₁ := b) (c₂ := a) (h := h)
    (wordInterp k) x r (.inr (a.out i j))

private theorem local_output (q : ℕ) (x : Data n k (Fin (m+1)))
    (r : Tape k (stage n k q m).r) :
    ((eraseRegisters (stage n k q m).circuit).toGadget (wordInterp k)).output x r 0 =
      shares q x := by
  rw [erased_output,(stage n k q m).output]
  exact run x r

/-- The ordinary path has the scalar value of the local residue sum. -/
theorem decode_sum_value (q : ℕ) (x : Data n k (Fin (m+1))) (i : Fin 1) :
    ∀ r, xorSum (((decodeSum n k q m).toGadget (wordInterp k)).output x r i) =
      residueResult q (shares q x) := by
  let s := stage n k q m
  intro r
  dsimp [decodeSum] at r ⊢
  have hs := seq_many (b := eraseRegisters s.circuit) (a := decodeQ n k q)
    (h := (eraseRegisters_valid _ s.valid).1) x r i
  calc
    _ = xorSum (((decodeQ n k q).toGadget (wordInterp k)).output
        (((eraseRegisters s.circuit).toGadget (wordInterp k)).output x
          (seqRand (decodeQ n k q) (eraseRegisters s.circuit) r).1)
          (seqRand (decodeQ n k q) (eraseRegisters s.circuit) r).2 i) :=
      congrArg xorSum hs
    _ = residueResult q (shares q x) := by
      rw [decoder_value]
      congr 1
      exact local_output q x (seqRand (decodeQ n k q) (eraseRegisters s.circuit) r).1

/-- The registered path has the scalar value of the local residue sum. -/
theorem registered_decode_value (q : ℕ) (x : Data n k (Fin (m+1))) (i : Fin 1) :
    ∀ r, xorSum (((registeredDecodeSum n k q m).toGadget (regInterp (wordInterp k))).output x r i) =
      residueResult q (shares q x) := by
  let s := stage n k q m
  let A := RegBit.decoder n k q
  intro r
  let t := splitTape s.r A.stage.r r
  exact (congrArg xorSum ((s.seq A.stage).output x r i)).trans
    ((A.correct (s.run x t.1) t.2 i).trans (congrArg (residueResult q) (run x t.1)))

/-- Exact domain test on words only. No probe, tape or circuit occurs in the test. -/
def DecodeDomain (n k q m : ℕ) : Prop :=
  ∀ x : Data n k (Fin (m+1)), Canonical q x →
    (residueResult q (shares q x)).toNat = decodeBit q (total x % q)

/-- The decryption output on canonical shares, on every tape. -/
def DecodesSum {R W : Type} (q : ℕ)
    (G : Gadget (Fin (m+1)) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ x r i, Canonical q x → (xorSum (G.output x r i)).toNat = decodeBit q (total x % q)

/-- Necessary and sufficient arithmetic condition for the final bit alone. -/
theorem decode_domain_iff (n k q m : ℕ) :
    (DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) ↔ DecodeDomain n k q m) ∧
    (DecodesSum q ((registeredDecodeSum n k q m).toGadget (regInterp (wordInterp k))) ↔
      DecodeDomain n k q m) := by
  constructor <;> constructor
  · intro h x hx
    rw [← decode_sum_value q x 0 0]
    exact h x 0 0 hx
  · intro h x r i hx
    rw [decode_sum_value q x i r]
    exact h x hx
  · intro h x hx
    rw [← registered_decode_value q x 0 0]
    exact h x 0 0 hx
  intro h x r i hx
  rw [registered_decode_value q x i r]
  exact h x hx

/-- The spare-bit domain works for all arities, including zero shares. -/
theorem decode_sums (n k q m : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) ∧
    DecodesSum q ((registeredDecodeSum n k q m).toGadget (regInterp (wordInterp k))) := by
  rw [(decode_domain_iff n k q m).1,(decode_domain_iff n k q m).2,and_self]
  intro x hx
  obtain ⟨a,b⟩ := shares_value hq ((local_iff k q hq).mpr (.inr (.inl hk))) x hx
  have h := decodeQ_correct n k q hq hk (fun _ => shares q x) 0 0 a
  rw [decoder_value,b] at h
  exact h

end Masking.PINIJoined
