/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredAdder

/-!
# Add-rotate-XOR rounds with glitch-robust conversions

The rotations, XORs and arithmetic additions are combinational. The conversions
use explicit registers. A probe may extend through several cells and several
rounds, including each use of an earlier state word or key.
-/

@[expose] public section

namespace Masking.PINIMixed

open Cslib.Circuits

variable {k r : ℕ}

namespace Registered.Arx

private def rotIdx : Wire 2 6 → Fin 2 :=
  Wire.elim id (fun j => if j.val < 3 then 0 else 1)

/-- The two shifts and the OR gate for each share. -/
def rotateCell (k a : ℕ) (left : Bool) :=
  sharewise 1 2 k (fun _ => if left then rotlExpr k a else rotrExpr k a)

private theorem rotSupport (p : Program (wordSignature k) 2 6)
    (h : p.evalVector (supportInterpretation (wordSignature k) 2) (fun i => {i}) =
      #v[{0},{0},{0},{1},{1},{1}]) :
    ∀ w, ∀ i ∈ p.wireSupport w, ∀ a j, stdSrc 1 2 0 i = .inl (a,j) → j = rotIdx w := by
  rintro (i | i)
  · rw [Program.wireSupport_input]
    fin_cases i <;> exact of_decide_eq_true rfl
  · change ∀ u ∈ (p.evalVector (supportInterpretation (wordSignature k) 2)
      (fun j => {j}))[i.val], ∀ a j, stdSrc 1 2 0 u = .inl (a,j) → j = rotIdx (.gate i)
    rw [h]
    fin_cases i <;> exact of_decide_eq_true rfl

private theorem rotOut (out : Fin 1 → Fin 2 → Option (Wire 2 6))
    (h₀ : out 0 0 = some (.gate 2)) (h₁ : out 0 1 = some (.gate 5)) :
    ∀ i j, ∀ w ∈ out i j, rotIdx w = j := by
  intro i j w hw
  change out i j = some w at hw
  rw [Subsingleton.elim i 0] at hw
  fin_cases j
  · rw [← Option.some.inj (h₀.symm.trans hw)]
    rfl
  · rw [← Option.some.inj (h₁.symm.trans hw)]
    rfl

private def gate {g : ℕ} (p : Program (wordSignature k) 2 g) (op : WordOp k) (ids : List ℕ)
    (h : ∀ i : Fin ((wordSignature k).Arity op), (resolve 2 g (ids.getD i.val 0)).isSome) :
    Program (wordSignature k) 2 (g+1) :=
  p.gate ⟨op, fun i => (resolve 2 g (ids.getD i.val 0)).get (h i)⟩

private def rotProg (k a : ℕ) (left : Bool) : Program (wordSignature k) 2 6 := by
  let f : WordOp k := if left then .shl (a % k) else .shr (a % k)
  let g : WordOp k := if left then .shr (k - a % k) else .shl (k - a % k)
  let p := gate .empty f [0] (by cases left <;> exact of_decide_eq_true rfl)
  let p := gate p g [0] (by cases left <;> exact of_decide_eq_true rfl)
  let p := gate p .or [2,3] (of_decide_eq_true rfl)
  let p := gate p f [1] (by cases left <;> exact of_decide_eq_true rfl)
  let p := gate p g [1] (by cases left <;> exact of_decide_eq_true rfl)
  exact gate p .or [5,6] (of_decide_eq_true rfl)

private theorem rotVec (k a : ℕ) (left : Bool) :
    (rotProg k a left).evalVector (supportInterpretation (wordSignature k) 2) (fun i => {i}) =
      #v[{0},{0},{0},{1},{1},{1}] := by
  cases left <;> rfl

private theorem rotAux (k a : ℕ) (left : Bool) (t : ℕ)
    (out : Fin 1 → Fin 2 → Option (Wire 2 6))
    (h₀ : out 0 0 = some (.gate 2)) (h₁ : out 0 1 = some (.gate 5)) :
    let c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
      ⟨2,0,6,rotProg k a left,stdSrc 1 2 0,out⟩
    IsRobustPINI (c.toGadget (wordInterp k)) c.combinational.glitchExt t := by
  intro c
  exact RegisterCircuit.isRobustPINI_of_wireSupport c.combinational (wordInterp k) rotIdx
    (rotSupport _ (rotVec k a left)) (rotOut out h₀ h₁) t

private def rotModel (k a : ℕ) (left : Bool) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  ⟨2,0,6,rotProg k a left,stdSrc 1 2 0,fun i j =>
    (([[4,7]] : List (List ℕ))[i.val]?.bind (·[j.val]?)).bind (resolve 2 6)⟩

private theorem rotEq (k a : ℕ) (left : Bool) :
    rotateCell k a left = rotModel k a left := by
  have e : List.finRange 2 = [0,1] := by decide
  cases left <;>
    simp only [rotateCell, sharewise, sharewiseBody, e, List.mapM_cons, List.mapM_nil,
      Bool.false_eq_true, ite_false, ite_true, rotrExpr, rotlExpr, SExpr.emit] <;> rfl

/-- Each rotation for two shares isolates the two share indices. -/
theorem rotSecure (k a : ℕ) (left : Bool) (t : ℕ) :
    IsRobustPINI ((rotateCell k a left).toGadget (wordInterp k))
      (rotateCell k a left).combinational.glitchExt t := by
  rw [rotEq]
  exact rotAux k a left t (rotModel k a left).out rfl rfl

/-- Right rotation with combinational cones. -/
def rotR (k a : ℕ) : RCell (rotrCell 2 k a) :=
  RCell.word (rotateCell k a false) (rotSecure k a false) _ _ _

/-- Left rotation with combinational cones. -/
def rotL (k a : ℕ) : RCell (rotlCell 2 k a) :=
  RCell.word (rotateCell k a true) (rotSecure k a true) _ _ _

/-- Share-wise addition with combinational cones. -/
def add (k : ℕ) : RCell (addCell 2 k) :=
  RCell.word (addGadget 2 k) (fun t => addGadget_isRobustPINI 2 k t (fun _ => false)) _ _ _

/-- Share-wise XOR with combinational cones. -/
def xor (k : ℕ) : RCell (xorCell 2 k) :=
  RCell.word (xorGadget 2 k) (fun t => xorGadget_isRobustPINI 2 k t (fun _ => false)) _ _ _

/-- Boolean to arithmetic cell with explicit registers. -/
def b2a (k : ℕ) : RCell (Conv.ofReg (robustB2A k)).b2aCell :=
  RCell.conv (robustB2A k) (robustB2A_isRobustPINI k) .bool .arith

/-- Arithmetic to Boolean cell with explicit registers. -/
def a2b (k : ℕ) : RCell (Conv.ofReg (robustA2B k)).a2bCell :=
  RCell.conv (robustA2B k) (robustA2B_isRobustPINI k) .arith .bool

/-- Append the eight cells and propagate glitches at every connection. -/
def step {ι κ : Type} [DecidableEq ι] [Fintype κ] {N : MNet 2 k ι κ}
    (s : RNet N) (a b : ℕ) (px py pk : κ) :
    RNet (arxStep (Conv.ofReg (robustB2A k)) (Conv.ofReg (robustA2B k)) a b N px py pk) :=
  (((((((s.snoc (rotR k a) fun _ => px).snoc
    (b2a k) fun _ => .inr 0).snoc
    (b2a k) fun _ => .inl (.inl py)).snoc
    (add k) fun i => if i = 0 then .inl (.inr 0) else .inr 0).snoc
    (a2b k) fun _ => .inr 0).snoc
    (xor k) fun i => if i = 0 then .inr 0 else .inl (.inl (.inl (.inl (.inl pk))))).snoc
    (rotL k b) fun _ => .inl (.inl (.inl (.inl (.inl (.inl py)))))).snoc
    (xor k) fun i => if i = 0 then .inr 0 else .inl (.inr 0)

end Registered.Arx

/-- The network with registered conversions and independent tapes in each cell. -/
abbrev registeredArx (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :=
  arxRounds (Conv.ofReg (robustB2A k)) (Conv.ofReg (robustA2B k)) a b key m

/-- The actual extended probes and register counts of the network of rounds. -/
def registeredArxNet (k a b : ℕ) (key : ℕ → Fin r) :
    (m : ℕ) → RNet (registeredArx k a b key m).net
  | 0 => RNet.nil
  | m+1 =>
    let S := registeredArx k a b key m
    Registered.Arx.step (registeredArxNet k a b key m) a b S.px S.py
      (S.net.toNetwork.input (.inr (key m)))

/-- All rounds compute the specified state including both rotations and the selected key. -/
theorem registeredArx_implements (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    Implements (registeredArx k a b key m).gadget (xorEncoding 2 k) (xorEncoding 2 k)
      fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2 :=
  arxRounds_implements (B := Conv.ofReg (robustB2A k)) (A := Conv.ofReg (robustA2B k))
    a b key (robustB2A_implements k) (robustA2B_implements k) m

/-- Glitch-robust PINI through any number of rounds with an arbitrary key schedule. -/
theorem registeredArx_isRobustPINI (k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    IsRobustPINI (registeredArx k a b key m).gadget (registeredArxNet k a b key m).ext t :=
  ((registeredArxNet k a b key m).secure t).comapOutputs _

/-- One extended probe reveals no information about the encoded state or keys. -/
theorem registeredArx_isRobustProbingSecure (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    IsRobustProbingSecure (registeredArx k a b key m).gadget (registeredArxNet k a b key m).ext
      (xorEncoding 2 k) 1 :=
  (registeredArx_isRobustPINI k a b key m 1).isRobustProbingSecure (xorEncoding_isPrivate 1 k)

/-- The product of the cell tapes has exactly the declared size. -/
theorem registeredArx_card_rand (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    Fintype.card (registeredArx k a b key m).net.toNetwork.Rand =
      (2 ^ k) ^ (registeredArx k a b key m).net.rands := by
  rw [arxRounds_rands]
  exact arxRounds_card_rand a b key (Conv.ofReg_randOk _) (Conv.ofReg_randOk _) m

private theorem regs (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    (registeredArxNet k a b key m).regs =
      m * (2 * (robustB2A k).regCount + (robustA2B k).regCount) := by
  induction m with
  | zero => exact (Nat.zero_mul _).symm
  | succ m ih =>
    change (registeredArxNet k a b key m).regs + 0 + (robustB2A k).regCount +
      (robustB2A k).regCount + 0 + (robustA2B k).regCount + 0 + 0 + 0 = _
    rw [ih, Nat.succ_mul m]
    omega

/-- Total gates including registers, number of registers and number of random words. -/
theorem registeredArx_cost (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    ((registeredArx k a b key m).net.gates, (registeredArxNet k a b key m).regs,
      (registeredArx k a b key m).net.rands) =
      if k ≤ 1 then (42*m,6*m,4*m) else (m*(11*k+46),m*(3*k+6),8*m) := by
  rw [regs, arxRounds_gates, arxRounds_rands]
  change (m * (2 * (robustB2A k).size + (robustA2B k).size + 9 * 2), _,
    m * (2 * (robustB2A k).randCount + (robustA2B k).randCount)) = _
  have hb := robustB2A_cost k
  rw [hb.1, hb.2.1, hb.2.2.2]
  split
  · rename_i h
    have ha := robustA2B_cost_small k h
    rw [ha.1, ha.2.1, ha.2.2.2]
    exact Prod.ext (Nat.mul_comm _ _) (Prod.ext (Nat.mul_comm _ _) (Nat.mul_comm _ _))
  · rename_i h
    have ha := robustA2B_cost k (by omega)
    rw [ha.1, ha.2.1, ha.2.2.2]
    exact Prod.ext (congrArg (m * ·) (by omega))
      (Prod.ext (congrArg (m * ·) (by omega)) (Nat.mul_comm _ _))

end Masking.PINIMixed
