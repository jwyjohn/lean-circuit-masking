/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredB2A

/-!
# A two-share glitch-robust arithmetic to Boolean conversion

The circuit stores the carry word XOR the first random word. Four registered terms
produce the next masked carry. For each fixed input their tuple is a permutation
of the four random words. Two terms are independent of the step number.
The circuit computes them once. The register on each updated carry isolates
successive uses of the same tape.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Registered.A2B

variable {k g q D i d : ℕ}

/-- Masked carry at step `i`. -/
def z (i : ℕ) : Val k 4 := fun u => goubinU u.x u.y i ^^^ u.ρ 0

/-- Second output share. -/
def yMask : Val k 4 := fun u => u.y ^^^ u.ρ 0

/-- The first term is constant throughout the loop. -/
def cross : Val k 4 := fun u => ((u.x &&& yMask u) <<< 1) ^^^ u.ρ 1

/-- The second constant term supplies the mask of the new carry. -/
def correction : Val k 4 := fun u =>
  ((u.y &&& u.ρ 0) <<< 1) ^^^ u.ρ 1 ^^^ u.ρ 2 ^^^ u.ρ 3 ^^^ u.ρ 0

/-- The masked product of the first share and the current carry wire. -/
def termX (i : ℕ) : Val k 4 := fun u => ((u.x &&& z i u) <<< 1) ^^^ u.ρ 2

/-- The masked product of the second share and the current carry wire. -/
def termY (i : ℕ) : Val k 4 := fun u => ((u.y &&& z i u) <<< 1) ^^^ u.ρ 3

private theorem products (x y c s : BitVec k) :
    (x &&& (y ^^^ s)) ^^^ (y &&& s) ^^^ (x &&& (c ^^^ s)) ^^^ (y &&& (c ^^^ s)) =
      (c &&& (x ^^^ y)) ^^^ (x &&& y) := by
  ext j hj
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases x[j] <;> cases y[j] <;> cases c[j] <;> cases s[j] <;> rfl

private theorem cancel (a b c d s p q r : BitVec k) :
    a ^^^ p ^^^ (b ^^^ p ^^^ q ^^^ r ^^^ s) ^^^ (c ^^^ q) ^^^ (d ^^^ r) =
      a ^^^ b ^^^ c ^^^ d ^^^ s := by
  calc
    _ = a ^^^ b ^^^ c ^^^ d ^^^ s ^^^ (p ^^^ p) ^^^ (q ^^^ q) ^^^ (r ^^^ r) := by ac_rfl
    _ = _ := by simp

/-- Recombination advances the carry recursion and restores its mask. -/
theorem advance (i : ℕ) (u : Run k 4) :
    cross u ^^^ correction u ^^^ termX i u ^^^ termY i u = z (i + 1) u := by
  unfold cross correction termX termY yMask z
  rw [cancel, goubinU, ← products _ _ _ (u.ρ 0)]
  simp only [BitVec.shiftLeft_xor_distrib]

/-- The four terms immediately before recombination. -/
def terms (i : ℕ) (u : Run k 4) : Fin 4 → BitVec k :=
  ![cross u, correction u, termX i u, termY i u]

/-- Couple the four registers at index 0. At fixed inputs and step their XOR
determines the first random word. Three terms then determine the other words. -/
theorem matchTerms (i : ℕ) : Matches (fun u v : Run k 4 => terms i u = terms i v) 0 := by
  apply matchTuple
  intro x y a b e
  have hx : cross ⟨x,y,a⟩ = cross ⟨x,y,b⟩ := congrFun e 0
  have hd : correction ⟨x,y,a⟩ = correction ⟨x,y,b⟩ := congrFun e 1
  have hp : termX i ⟨x,y,a⟩ = termX i ⟨x,y,b⟩ := congrFun e 2
  have hq : termY i ⟨x,y,a⟩ = termY i ⟨x,y,b⟩ := congrFun e 3
  have hz : z (i+1) ⟨x,y,a⟩ = z (i+1) ⟨x,y,b⟩ := by
    rw [← advance, ← advance, hx, hd, hp, hq]
  have h₀ : a 0 = b 0 := (BitVec.xor_right_inj _).mp hz
  funext j
  fin_cases j
  · exact h₀
  · simpa [cross, yMask, h₀, BitVec.xor_right_inj] using hx
  · simpa [termX, z, h₀, BitVec.xor_right_inj] using hp
  · simpa [termY, z, h₀, BitVec.xor_right_inj] using hq

/-- The two registers used in every step. -/
def fixed : Scope k 4 := fun u v => cross u = cross v ∧ correction u = correction v

/-- Any projection of the tuple uses the same permutation. -/
theorem safeFixed : Safe (fixed : Scope k 4) := by
  refine ⟨0, fun x y x' y' h => ?_⟩
  obtain ⟨E,e⟩ := matchTerms 0 x y x' y' h
  exact ⟨E, fun ρ => ⟨congrFun (e ρ) 0, congrFun (e ρ) 1⟩⟩

/-- Agreement for a product of a local share and a masked word. -/
def view (j : Fin 2) (f : Val k 4) : Scope k 4 := fun u v =>
  (if j = 0 then u.x = v.x else u.y = v.y) ∧ f u = f v ∧ ∀ i, i ≠ 0 → u.ρ i = v.ρ i

/-- The second output share conceals its input from the first branch. -/
theorem safeCross : Safe (view 0 yMask : Scope k 4) :=
  ⟨0, matchMask (fun _ y => y) 0⟩

/-- Either branch can combine its local share with the masked carry. -/
theorem matchCarry (i : ℕ) (j : Fin 2) : Matches (view j (z i) : Scope k 4) j :=
  matchMask (fun x y => goubinU x y i) j

/-- The loop keeps two fixed wires and the current masked carry. -/
structure State (k g q D i d : ℕ) where
  /-- The current prefix. -/
  block : Block k 4 g q D
  /-- Registered second output. -/
  y : Pin block yMask 1 (same yMask)
  /-- XOR of the two fixed registered terms. -/
  base : Pin block (fun u => cross u ^^^ correction u) 2 fixed
  /-- The first random input at step zero and a registered value after each update. -/
  carry : Pin block (z i) d (same (z i))

/-- Compute the two fixed terms once. The initial masked carry is the first random word. -/
def initial (h : 2 ≤ D) : State k 14 3 D 0 0 := by
  let p := start k 4 D
  let y := binary .xor safeY ((Y p).see fun _ _ h => h.1)
    ((R p 0).see fun _ _ h => congrFun h.2 0)
  let yr := register y.last (show 1 ≤ D by omega)
  let a := binary .and safeCross ((X yr.next).see fun _ _ h => h.1)
    (yr.last.see fun _ _ h => h.2.1)
  let b := twice safeCross a.last
  let c := binary .xor safeCross b.last ((R b.next 1).see fun _ _ h => h.2.2 1 (by decide))
  let cr := register c.last h
  let wy := cr.keep (c.keep (b.keep (a.keep yr.last)))
  let d := binary .and safeY ((Y cr.next).see fun _ _ h => h.1)
    ((R cr.next 0).see fun _ _ h => congrFun h.2 0)
  let e := twice safeY d.last
  let f := binary .xor safeY e.last ((R e.next 1).see fun _ _ h => congrFun h.2 1)
  let l := binary .xor safeY f.last ((R f.next 2).see fun _ _ h => congrFun h.2 2)
  let m := binary .xor safeY l.last ((R l.next 3).see fun _ _ h => congrFun h.2 3)
  let n := binary .xor safeY m.last ((R m.next 0).see fun _ _ h => congrFun h.2 0)
  let nr := register n.last (show 1 ≤ D by omega)
  let wc := nr.keep (n.keep (m.keep (l.keep (f.keep (e.keep (d.keep cr.last))))))
  let wy' := nr.keep (n.keep (m.keep (l.keep (f.keep (e.keep (d.keep wy))))))
  let base := binary .xor safeFixed (wc.see fun _ _ h => h.1) (nr.last.see fun _ _ h => h.2)
  have hz (u : Run k 4) : u.ρ 0 = z 0 u := by simp [z, goubinU]
  exact ⟨base.next, base.keep wy', base.last, (R base.next 0).change hz rfl
    fun u v e => (hz u).trans (e.trans (hz v).symm)⟩

/-- One new carry step adds four gates per product, two XOR gates and a register. -/
def step (s : State k g q D i d) (hd : max 2 (d + 1) + 1 ≤ D) :
    State k (g+11) (q+3) D (i+1) (max 2 (d + 1) + 1) := by
  have hx : Safe (view 0 (z i) : Scope k 4) := ⟨0,matchCarry i 0⟩
  have hy : Safe (view 1 (z i) : Scope k 4) := ⟨1,matchCarry i 1⟩
  let a := binary .and hx (s.carry.see fun _ _ h => h.2.1)
    ((X s.block).see fun _ _ h => h.1)
  let b := twice hx a.last
  let c := binary .xor hx b.last ((R b.next 2).see fun _ _ h => h.2.2 2 (by decide))
  let t := register c.last (show max (max d 0) 0 + 1 ≤ D by omega)
  let w := t.keep (c.keep (b.keep (a.keep s.carry)))
  let y := t.keep (c.keep (b.keep (a.keep s.y)))
  let base := t.keep (c.keep (b.keep (a.keep s.base)))
  let l := binary .and hy (w.see fun _ _ h => h.2.1)
    ((Y t.next).see fun _ _ h => h.1)
  let m := twice hy l.last
  let n := binary .xor hy m.last ((R m.next 3).see fun _ _ h => h.2.2 3 (by decide))
  let u := register n.last (show max (max d 0) 0 + 1 ≤ D by omega)
  let tx := u.keep (n.keep (m.keep (l.keep t.last)))
  let base' := u.keep (n.keep (m.keep (l.keep base)))
  let y' := u.keep (n.keep (m.keep (l.keep y)))
  have htx (v : Run k 4) : ((z i v &&& v.x) <<< 1) ^^^ v.ρ 2 = termX i v := by
    rw [BitVec.and_comm, termX]
  have hty (v : Run k 4) : ((z i v &&& v.y) <<< 1) ^^^ v.ρ 3 = termY i v := by
    rw [BitVec.and_comm, termY]
  have hs : Safe (fun u v : Run k 4 => terms i u = terms i v) := ⟨0,matchTerms i⟩
  let v := binary .xor hs (base'.see fun _ _ h => ⟨congrFun h 0, congrFun h 1⟩)
    (tx.change htx (show max (max d 0) 0 + 1 = d+1 by omega)
      fun a b e => (htx a).trans ((congrFun e 2).trans (htx b).symm))
  let w' := binary .xor hs v.last (v.keep u.last |>.change hty
    (show max (max d 0) 0 + 1 = d+1 by omega)
    fun a b e => (hty a).trans ((congrFun e 3).trans (hty b).symm))
  let last := register (w'.last.change (T := fun u v => terms i u = terms i v)
    (advance i) (show max (max 2 (d+1)) (d+1) = max 2 (d+1) by omega) fun _ _ e => e) hd
  exact ⟨last.next, last.keep (w'.keep (v.keep y')), last.keep (w'.keep (v.keep base')),
    last.last⟩

/-- After `m + 1` iterations the longest path has `2 * m + 3` registers. -/
def loop (k D : ℕ) : (m : ℕ) → 2 * m + 3 ≤ D →
    State k (14 + 11 * (m+1)) (3 + 3 * (m+1)) D (m+1) (2 * m + 3)
  | 0, h => step (initial (by omega)) (by omega)
  | m+1, h => by
    have e : 2 * (m+1) + 3 = max 2 (2 * m + 3 + 1) + 1 := by omega
    rw [e, Nat.mul_succ 11 (m+1), Nat.mul_succ 3 (m+1), ← Nat.add_assoc, ← Nat.add_assoc]
    exact step (loop k D m (by omega)) (by omega)

/-- Apply `m + 1` carry updates and XOR the result with share 0.
The outputs encode the sum for `k ≤ m + 2`. -/
def design (k m : ℕ) :
    Design k 4 (14 + 11 * (m+1) + 1) (3 + 3 * (m+1)) (2 * m + 3)
      (fun u => u.x ^^^ z (m+1) u) yMask := by
  let s := loop k (2*m+3) m le_rfl
  let a := binary .xor (S := view 0 (z (m+1))) ⟨0, matchCarry _ _⟩
    ((X s.block).see fun _ _ h => h.1) (s.carry.see fun _ _ h => h.2.1)
  exact ⟨a.next, _, localY, 1, a.last.change (fun _ => rfl) (Nat.zero_max _) (fun _ _ h => h),
    (a.keep s.y).see (fun u v h => congrArg₂ (· ^^^ ·) h.1 (congrFun h.2 0)),
    matchCarry _ _, matchY⟩

/-- At widths zero and one the two encodings agree. -/
def direct (k : ℕ) : Design k 0 0 0 0 Run.x Run.y :=
  let p := start k 0 0
  ⟨p, localX, localY, 0, (X p).see (fun _ _ h => h.1), (Y p).see (fun _ _ h => h.1),
    matchX, matchY⟩

end Registered.A2B

open Registered

/-- Two-share arithmetic to Boolean conversion. Only widths of at least two need carries. -/
def robustA2B (k : ℕ) : RegConversion k :=
  match k - 1 with
  | 0 => (A2B.direct k).circuit
  | m+1 => (A2B.design k m).circuit

/-- The output positions and all declared inputs have wires, including the direct case. -/
theorem robustA2B_valid (k : ℕ) : (robustA2B k).WellFormed ∧ (robustA2B k).Complete := by
  unfold robustA2B
  split
  · exact ⟨(A2B.direct k).wellFormed, (A2B.direct k).complete⟩
  · exact ⟨(A2B.design k _).wellFormed, (A2B.design k _).complete⟩

/-- The conversion preserves the secret for each input sharing and every tape. -/
theorem robustA2B_implements (k : ℕ) :
    Implements ((robustA2B k).toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s := by
  unfold robustA2B
  split
  · intro x ρ i
    change Fin 0 → BitVec k at ρ
    rw [Subsingleton.elim i 0, (A2B.direct k).output]
    simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two,
      add_eq_xor_goubinU (x 0 0) (x 0 1) 0 (by omega), goubinU]
  · rename_i m hm
    intro x ρ i
    change Fin 4 → BitVec k at ρ
    rw [Subsingleton.elim i 0, (A2B.design k m).output]
    simp only [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, A2B.yMask, A2B.z]
    rw [add_eq_xor_goubinU _ _ (m+1) (by omega)]
    calc
      _ = (x 0 0 ^^^ x 0 1 ^^^ goubinU (x 0 0) (x 0 1) (m+1)) ^^^ (ρ 0 ^^^ ρ 0) := by ac_rfl
      _ = _ := by simp

/-- Each masked carry update and the final output cones satisfy glitch-robust PINI. -/
theorem robustA2B_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((robustA2B k).toGadget (regInterp (wordInterp k))) (robustA2B k).glitchExt t := by
  unfold robustA2B
  split
  · exact (A2B.direct k).secure t
  · exact (A2B.design k _).secure t

/-- A single extended probe is independent of the arithmetic secret. -/
theorem robustA2B_isRobustProbingSecure (k : ℕ) :
    IsRobustProbingSecure ((robustA2B k).toGadget (regInterp (wordInterp k)))
      (robustA2B k).glitchExt (addEncoding 2 (BitVec k)) 1 :=
  (robustA2B_isRobustPINI k 1).isRobustProbingSecure (addEncoding_isPrivate 1 (BitVec k))

/-- Total gates, registers, register stages and random words for nontrivial widths. -/
theorem robustA2B_cost (k : ℕ) (hk : 2 ≤ k) :
    (robustA2B k).size = 11 * k + 4 ∧ (robustA2B k).regCount = 3 * k ∧
      latency (robustA2B k) = 2 * k - 1 ∧ (robustA2B k).randCount = 4 := by
  unfold robustA2B
  split
  · omega
  · rename_i m hm
    refine ⟨?_, (A2B.design k m).regCount.trans ?_, (A2B.design k m).latency_eq.trans ?_, rfl⟩
    · change 14 + 11 * (m+1) + 1 = _
      omega
    · omega
    · omega

/-- Direct wiring at widths zero and one costs no gates and no random words. -/
theorem robustA2B_cost_small (k : ℕ) (hk : k ≤ 1) :
    (robustA2B k).size = 0 ∧ (robustA2B k).regCount = 0 ∧
      latency (robustA2B k) = 0 ∧ (robustA2B k).randCount = 0 := by
  unfold robustA2B
  rw [Nat.sub_eq_zero_of_le hk]
  exact ⟨rfl, (A2B.direct k).regCount, (A2B.direct k).latency_eq, rfl⟩

end Masking.PINIMixed
