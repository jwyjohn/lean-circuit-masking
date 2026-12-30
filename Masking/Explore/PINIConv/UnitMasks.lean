/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitFold
public import Masking.Explore.PINIConv.UnitLimit
public import Masking.Explore.PINIConv.UnitOriginal

/-!
# Gate depth of the mask tree and joint depth bounds
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_le)

variable {k N n a d : ℕ} {e : Env k N} {xs : List WireId}

/-- Restrict through the mask conversion and final addition. -/
instance (base z n : ℕ) (rs xs : List WireId) :
    Back (Direct.addMasks (k := k) (N := N) base z n rs xs) := by
  unfold Direct.addMasks; infer_instance

/-- Restrict through the complete mask program. -/
instance (base z n : ℕ) (xs : List WireId) :
    Back (Direct.convert (k := k) (N := N) base z n xs) := by
  unfold Direct.convert; infer_instance

private theorem fresh_list (e : Env k N) (n : ℕ) :
    Check e d (freshRands e.base n) (Rows e n 0) := by
  intro s h
  have room : e.base + (s.nextRand + n) ≤ N := h.room
  refine ⟨Back.old e s h, le_rfl, fun _ h l => absurd h (not_le_of_gt l), by
    simp [freshRands], Nat.eq_zero_of_le_zero (peak_le.mpr ?_)⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  exact (e.rand (e.base + s.nextRand + i) (by omega) (by omega)).le

private theorem negs {z : ℕ} (hz : e.v z = 1) (h : Rows e n 0 xs) (hd : 2 ≤ d) :
    Check e d (xs.mapM (Word.sub z)) (fun ns => ns.length = n ∧ e.peak ns ≤ d) := by
  have t := tabulate (b := 2) e xs (Word.sub z) (fun _ => 2) (fun i hi =>
    (neg hz (Nat.eq_zero_of_le_zero (h.le hi)) hd).post fun _ eq => ⟨eq.ge,eq.le⟩)
  exact t.post fun _ ⟨_,r,_,u⟩ => ⟨r.len.trans h.len,r.eq.le.trans (u.trans hd)⟩

/-- Upper endpoint for a mask tree on n words with one more input share. -/
def maskHigh (n k : ℕ) := high n k + (n+1) + upper (n+1) k + 2*n

private theorem convert {z : ℕ} (hz : e.v z = 1) (h : Rows e (n+1) 0 xs) :
    Check e (maskHigh n k) (Direct.convert e.base z n xs)
      (Range e (n+1) (low n k+lower (n+1) k) (maskHigh n k)) := by
  have t : 2 ≤ maskHigh n k := by unfold maskHigh upper; omega
  unfold Direct.convert
  refine (fresh_list e n).bind fun rs hr => ?_
  refine (negs hz hr t).bind fun ns hn => ?_
  have a : Check e (maskHigh n k) (Direct.addMasks e.base z n rs xs)
      (Range e (n+1) (low n k+lower (n+1) k) (high n k+(n+1)+upper (n+1) k)) := by
    unfold Direct.addMasks maskHigh
    refine (first (direct_cert (Direct.dense_sound k) (.inl rfl) n) hz hr (n := n+1)
      (by omega) (by omega) (by omega)).bind fun ms hm => ?_
    obtain ⟨p,r,l,u⟩ := hm
    exact (direct (op := Direct.dense k) (.inl rfl) 0 (by omega) r h
      (d := maskHigh n k) (by unfold maskHigh; omega)).post
      fun _ ⟨q,s,v,w⟩ => ⟨q,s,by omega,by omega⟩
  refine a.bind fun ys hy => ?_
  obtain ⟨q,s,v,w⟩ := hy
  refine (recombine s (by unfold maskHigh; omega)).bind fun b hb => ?_
  exact ret ⟨_,⟨by simp [hn.1],rfl⟩,by rw [Depth.peak_cons]; omega,
    by rw [Depth.peak_cons]; exact max_le (by unfold maskHigh; omega) hn.2⟩

/-- The B2A split adds one core and a shrinking fold above the A2B mask subtree. -/
theorem mask_bounds (n k : ℕ) (hn : 1 ≤ n) :
    low n k+lower (n+1) k ≤ (piniRecB2A (n+1) k).depth (fun _ => 1) ∧
    (piniRecB2A (n+1) k).depth (fun _ => 1) ≤ maskHigh n k := by
  apply Cert.depth
  apply certify (piniRecB2A_buildOk (n+1) k)
  intro e he h
  rw [piniRecB2ABody,ite_eq_left (by omega),Nat.add_sub_cancel,← he]
  refine (const e _ (by unfold maskHigh; omega)).bind fun z hz => ?_
  refine (convert hz h).bind fun ds hd => ?_
  exact ret ⟨ds,rfl,hd⟩

/-- A common product bound with both parameters free. -/
def ProductBound (c : Rec.Circuit n k) :=
  n*ksRounds k ≤ c.depth (fun _ => 1) ∧ c.depth (fun _ => 1) ≤ 38*n*ksRounds k

private theorem bound {c : Rec.Circuit n k} (hc : Within c) (hn : 2 ≤ n) : ProductBound c :=
  ⟨(hc.bounds hn).1,(hc.bounds hn).2.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- All five circuits have depth linear in the shares times the number of rounds. -/
theorem growth (n k : ℕ) (hn : 2 ≤ n) :
    ProductBound (recA2B n k) ∧ ProductBound (xorRecA2B n k) ∧
    ProductBound (piniRecA2B n k) ∧ ProductBound (sparseRecA2B n k) ∧
    ProductBound (piniRecB2A n k) := by
  refine ⟨bound (original_bounds n k).1 hn,bound (original_bounds n k).2 hn,
    bound (direct_bounds n k).1 hn,bound (direct_bounds n k).2 hn,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨l,u⟩ := mask_bounds m k (by omega)
  constructor
  · refine le_trans ?_ l
    unfold lower
    rw [Nat.mul_succ,Nat.add_mul (m+1)]
    omega
  refine u.trans ?_
  unfold maskHigh
  rw [Nat.add_assoc (high m k) (m+1)]
  have h : 2*m ≤ 2*m*ksRounds k := by
    simpa using Nat.mul_le_mul_left (2*m) (one_le_ksRounds k)
  refine (Nat.add_le_add (Nat.add_le_add (high_le m k) (local_upper k hn)) h).trans ?_
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The same parameters violate the proposed bound in each of the five families. -/
theorem simultaneous (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧
      ∀ f ∈ [recA2B n k,xorRecA2B n k,piniRecA2B n k,sparseRecA2B n k,piniRecB2A n k],
        c*Nat.clog 2 n*(Nat.clog 2 k+1)+d*n < f.depth (fun _ => 1) := by
  obtain ⟨n,k,hn,w⟩ := witness c d
  obtain ⟨a,b,r,s,t⟩ := growth n k hn
  refine ⟨n,k,hn,fun f hf => w.trans_le ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact a.1
  · exact b.1
  · exact r.1
  · exact s.1
  · exact t.1

end Masking.PINIConv.UnitDepth
