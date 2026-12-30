/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Compression
public import Masking.Explore.PINIModQ.RegisteredBit

/-!
# Compression by disjoint rounding intervals

Test both endpoints of each nonzero output interval. The rounded
quotient can reach the alphabet size. In that case all tests return
zero. The XOR of the selected labels handles both ends of the range.
-/

@[expose] public section

namespace Masking.PINIModQ.Windows
open BCZ PINIMixed PINIMixed.Pipeline Prefix

variable {n k q d i : ℕ}

/-- First input whose rounded quotient reaches the positive integer `i`. -/
def endpoint (q d i : ℕ) := (i*q-q/2-1)/2^d + 1

/-- The public comparison is exactly a comparison on the rounded quotient. -/
theorem endpoint_le (hq : 0 < q) (hi : 0 < i) (d s : ℕ) :
    endpoint q d i ≤ s ↔ i ≤ (2^d*s+q/2)/q := by
  have := Nat.le_mul_of_pos_left q hi
  rw [endpoint, Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm s,
    Nat.le_div_iff_mul_le hq]
  omega

/-- Mask formed from the two biased prefix sums at index `i`. -/
def label (n q d i : ℕ) (x : BitVec k) : BitVec k :=
  let a := x + if n = 0 then 0 else bias k (endpoint q d i)
  let b := x + if n = 0 then 0 else bias k (endpoint q d (i+1))
  signMask (a ^^^ b) &&& BitVec.ofNat k i

private theorem flag (hk : 2*q ≤ 2^k) (hi : 0 < i) (hd : i ≤ 2^d)
    (x : BitVec k) (hx : x.toNat < q) :
    high (x + bias k (endpoint q d i)) =
      if i ≤ (2^d*x.toNat+q/2)/q then 1 else 0 := by
  have hq : 0 < q := by omega
  have hp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero] at hk
    omega
  have h : q ≤ 2^(k-1) := by
    have e : 2*2^(k-1) = 2^k := by rw [← pow_succ', Nat.sub_add_cancel hp]
    omega
  have he : endpoint q d i ≤ q := by
    rw [endpoint_le hq hi, Nat.le_div_iff_mul_le hq]
    exact (Nat.mul_le_mul_right q hd).trans (Nat.le_add_right _ _)
  apply BitVec.eq_of_toNat_eq
  rw [(high_bias_iff hp (he.trans h) x).mpr (by omega)]
  simp only [endpoint_le hq hi]
  split <;> simp [BitVec.toNat_one hp]

/-- Exactly the interval of index `i` emits that index. -/
theorem label_eq (hn : 0 < n) (hk : 2*q ≤ 2^k) (hi : 0 < i) (hd : i < 2^d)
    (x : BitVec k) (hx : x.toNat < q) :
    label n q d i x =
      if (2^d*x.toNat+q/2)/q = i then BitVec.ofNat k i else 0 := by
  have lin : IsXorLinear (high (k := k)) := isXorLinear_ushiftRight _
  simp only [label,ite_eq_right hn.ne']
  change -(high (_ ^^^ _)) &&& _ = _
  rw [lin,flag hk hi hd.le x hx,flag hk (Nat.succ_pos i) hd x hx]
  split <;> split <;> split <;> first | omega | simp [BitVec.neg_one_eq_allOnes]

/-- XOR the labels in positions one through `m+1`. -/
def combine (n q d : ℕ) (x : BitVec k) : ℕ → BitVec k
  | 0 => label n q d 1 x
  | m+1 => combine n q d x m ^^^ label n q d (m+2) x

private theorem partial_eq (hn : 0 < n) (hk : 2*q ≤ 2^k) (x : BitVec k) (hx : x.toNat < q)
    (m : ℕ) (hm : m+1 < 2^d) :
    combine n q d x m =
      if (2^d*x.toNat+q/2)/q ≤ m+1 then BitVec.ofNat k ((2^d*x.toNat+q/2)/q) else 0 := by
  induction m with
  | zero =>
    rw [combine,label_eq hn hk (by decide) hm x hx]
    generalize (2^d*x.toNat+q/2)/q = a
    rcases a with _ | _ | a <;> simp
  | succ m ih =>
    rw [combine,ih (by omega),label_eq hn hk (by omega) hm x hx]
    generalize (2^d*x.toNat+q/2)/q = a
    by_cases h : a = m+2
    · subst a
      simp
    simp [h]
    split <;> split <;> first | rfl | omega

/-- One interval per nonzero label suffices at positive precision.
The quotient `2^d` maps to zero. -/
theorem combine_eq (hn : 0 < n) (hk : 2*q ≤ 2^k) (hd : 0 < d) (hw : d ≤ k)
    (x : BitVec k) (hx : x.toNat < q) :
    (combine n q d x (2^d-2)).toNat = compressValue q d x.toNat := by
  have hq : 0 < q := by omega
  have h : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have u : (2^d*x.toNat+q/2)/q < 2^d + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul]
    exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hx (by positivity)) (by omega)
  rw [partial_eq hn hk x hx _ (by omega),compressValue]
  split
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · simp [show (2^d*x.toNat+q/2)/q = 2^d by omega]

/-- Two high-bit comparisons share the final sign broadcast and label mask. -/
def select (n k i : ℕ) : Op n k 1 1 (fun x _ => signMask (x 0) &&& BitVec.ofNat k i)
    (4*n) 0 0 0 := by
  let st := localStage 4 0 0 (fun x : Data n k (Fin 1) =>
      fun j => signMask (x 0 j) &&& BitVec.ofNat k i) (fun _ _ _ _ _ _ hs p => by
    let a := Table.unary (.shr (k-1)) hs (p 0)
    let b := Table.unary .neg hs a.result
    let c := Table.lit b.next hs (BitVec.ofNat k i)
    let r := binary .and hs (c.keep b.result) c.result
    exact (((a.follow b).follow c).follow r).give (r.result.cast (fun _ => rfl) (Nat.max_zero _)))
  refine ⟨st,fun x _ _ => ?_,Nat.mul_comm _ _,Nat.mul_zero _,rfl,rfl⟩
  exact xorSum_map (fun a => signMask a &&& BitVec.ofNat k i) (by simp [signMask])
    (fun a b => by rw [signMask_linear a b]; exact isXorLinear_and_const _ _ _) (x 0)

/-- A registered interval uses the two public sums of the comparison circuit. -/
def window (n k q d i : ℕ) : Op n k 1 1 (fun x _ => label n q d i (x 0))
    (2*addGates n k + 11*n) (2*addRegs n k) (2*addWords n k) (addDepth k) :=
  ((((RegBit.biased n k (endpoint q d i)).pair (RegBit.biased n k (endpoint q d (i+1)))).seq
    (Box.xor n k)).seq (select n k i)).change (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl

/-- Parallel windows have a common register depth. Each new window adds one XOR per row. -/
def parallel (n k q d : ℕ) (m : ℕ) :
    Op n k 1 1 (fun x _ => combine n q d (x 0) m)
      ((m+1)*(2*addGates n k + 11*n) + m*n) ((m+1)*(2*addRegs n k))
      ((m+1)*(2*addWords n k)) (addDepth k) := by
  induction m with
  | zero => exact (window n k q d 1).change (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl
  | succ m ih =>
    exact ((ih.pair (window n k q d (m+2))).seq (Box.xor n k)).change (fun _ _ => rfl)
      (by ring) (by ring) (by ring) rfl

end Masking.PINIModQ.Windows
