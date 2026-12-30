/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinRows

/-!
# Heights of the product rows after erasure
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open PINIMixed PINIMixed.Pipeline PINIMixed.Pipeline.Product

variable {n k d m u z : ℕ} {C : Context k} {p : Block C}

private theorem checked {f f' : C.Run → BitVec k} {S : Rel C} {e : ℕ} (op : Bin)
    (s : Safe C S) (x : Pin p f d S) (y : Pin p f' e S)
    (h : ht (binary op s x y).result ≤ u) : Track (binary op s x y) u :=
  binary_ok _ _ _ _ ((binary_ht ..).symm.le.trans h)

/-- The cross term has three word layers from either operand. -/
theorem cross_path (A : Args n C d) (i j : Fin n) (h : i ≠ j)
    (a : Pin p (fun u => A.x u 0 i) (d+1) (A.s i))
    (na : Pin p (fun u => ~~~(A.x u 0 i)) (d+1) (A.s i))
    (b : Pin p (fun u => A.x u 1 j) d (A.s j))
    (r : Pin p (fun u => A.a u (slot i j h)) 0
      (fun u v => A.a u (slot i j h) = A.a v (slot i j h)))
    (ha : ht a ≤ z) (hn : ht na = ht a+1) (hb : ht b ≤ z) (hr : ht r = 0)
    (hu : z+3 ≤ u) :
    Track (cross A i j h a na b r) u ∧
      ht (cross A i j h a na b r).result = max (ht a) (ht b)+3 := by
  unfold cross
  extract_lets hd rr l lr L v vr V w wr W t Z
  have hrr : Track rr u := reg_ok _ _ (by omega)
  have el : ht l.result = ht a+2 := by
    unfold l
    rw [binary_ht]
    change max (ht (rr.keep na)) (ht rr.result)+1 = _
    rw [hrr.old,show ht rr.result = ht r from reg_ht ..,hn,hr,Nat.max_zero]
  have hl : Track l u := checked _ _ _ _ (el.le.trans (by omega))
  have hlr : Track lr u := reg_ok _ _ (show ht l.result ≤ u from el.le.trans (by omega))
  have hL : Track L u := hrr.follow (hl.follow hlr)
  have ev : ht v.result = ht b+1 := by
    unfold v
    rw [binary_ht]
    change max (ht (L.keep b)) (ht (L.keep r))+1 = _
    rw [hL.old,hL.old,hr,Nat.max_zero]
  have hv : Track v u := checked _ _ _ _ (ev.le.trans (by omega))
  have hvr : Track vr u := reg_ok _ _ (show ht v.result ≤ u from ev.le.trans (by omega))
  have hV : Track V u := hL.follow (hv.follow hvr)
  have ew : ht w.result = max (ht a) (ht b+1)+1 := by
    unfold w
    rw [binary_ht]
    change max (ht (V.keep a)) (ht vr.result)+1 = _
    rw [hV.old,show ht vr.result = ht v.result from reg_ht ..,ev]
  have hw : Track w u := checked _ _ _ _ (ew.le.trans (by omega))
  have hwr : Track wr u := reg_ok _ _ (show ht w.result ≤ u from ew.le.trans (by omega))
  have hW : Track W u := (hv.follow hvr).follow (hw.follow hwr)
  have et : ht t.result = max (ht a) (ht b)+3 := by
    unfold t
    rw [binary_ht]
    change max (ht (W.keep L.result)) (ht wr.result)+1 = _
    rw [hW.old,show ht L.result = ht l.result from reg_ht _ hd,
      show ht wr.result = ht w.result from reg_ht ..,el,ew]
    omega
  have ht' : Track t u := checked _ _ _ _ (et.le.trans (by omega))
  exact ⟨(hL.follow (hW.follow ht')).give _,et⟩

/-- In the initial product the first cross term starts a fold of length n minus two. -/
theorem off_path (A : Args (m+2) C d) (i : Fin (m+2))
    (x : ∀ l j, Pin p (fun u => A.x u l j) d (A.s j))
    (r : ∀ j, Pin p (fun u => A.a u j) 0 (fun u v => A.a u j = A.a v j))
    (hx : ∀ l j, ht (x l j) ≤ z) (hr : ∀ j, ht (r j) = 0) (hu : z+(m+2)+1 ≤ u) :
    Track (offRow A i x r) u ∧ ht (x 0 i)+(m+2)+1 ≤ ht (offRow A i x r).result ∧
      ht (offRow A i x r).result ≤ z+(m+2)+1 := by
  unfold offRow
  extract_lets hd hs a ai na pre f cols sum t
  have hi := hx 0 i
  have ha : Track a u := reg_ok _ _ (hi.trans (by omega))
  have ea : ht ai = ht (x 0 i) := reg_ht ..
  have hn : Track na u := inv_ok _ _ (by omega)
  have en : ht na.result = ht ai+1 := inv_ht ..
  have hp : Track pre u := ha.follow hn
  have hc : Track cols u ∧ ∀ j, ht (x 0 i)+3 ≤ ht (cols.result j) ∧ ht (cols.result j) ≤ z+3 := by
    unfold cols
    apply tab _ _ _ _ _ (fun _ v => ht (x 0 i)+3 ≤ v ∧ v ≤ z+3)
    intro b l hl j
    obtain ⟨h,e⟩ := cross_path A i (column i j) (column_ne i j) (l (na.keep ai)) (l na.result)
      (l (pre.keep (x 1 (column i j)))) (l (pre.keep (r (slot i _ (column_ne i j)))))
      (z := z) (by erw [hl,hn.old,ea]; exact hi) (by erw [hl,hl,hn.old,en])
      (by rw [hl,hp.old]; exact hx ..) (by rw [hl,hp.old,hr]) (show z+3 ≤ u by omega)
    refine ⟨h,?_⟩
    dsimp only
    erw [e,hl,hl,hn.old,hp.old,ea]
    exact ⟨Nat.add_le_add_right (le_max_left ..) _,Nat.add_le_add_right (max_le hi (hx ..)) _⟩
  obtain ⟨htc,b⟩ := hc
  obtain ⟨h,l,v⟩ := fold (A.safe (.out i)) (cols.result 0)
    (fun t j => f t j.succ) (fun j => cols.result j.succ)
    (b 0).2 (fun j => (b j.succ).2) (show z+3+m ≤ u by omega)
  have res : Track t u := hp.follow (htc.follow h)
  refine ⟨⟨res.old,res.bound⟩,?_,?_⟩
  · exact le_trans (by omega : ht (x 0 i)+(m+2)+1 ≤ ht (x 0 i)+3+m)
      ((Nat.add_le_add_right (b 0).1 m).trans l)
  exact v.trans (by omega)

/-- A full row includes a diagonal product and all the other columns. -/
theorem row_path (A : Args n C d) (i : Fin n)
    (x : ∀ l j, Pin p (fun u => A.x u l j) d (A.s j))
    (r : ∀ j, Pin p (fun u => A.a u j) 0 (fun u v => A.a u j = A.a v j))
    (hx : ∀ l j, ht (x l j) ≤ z) (hr : ∀ j, ht (r j) = 0) (hu : z+n+2 ≤ u) :
    Track (row A i x r) u ∧ ht (x 1 i)+n ≤ ht (row A i x r).result ∧
      ht (row A i x r).result ≤ z+n+2 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    unfold row
    dsimp (config := {zeta := false}) only [Nat.casesAuxOn]
    extract_lets hd hs a b ab ai t tr na pre e j ne f cols diag sum y
    have hi := hx 0 i
    have hj := hx 1 i
    have ha : Track a u := reg_ok _ _ (hi.trans (by omega))
    have eb : ht (a.keep (x 1 i)) = ht (x 1 i) := ha.old _
    have hb : Track b u := reg_ok _ _ (eb.le.trans (hj.trans (by omega)))
    have ea : ht ai = ht (x 0 i) := (hb.old a.result).trans (reg_ht ..)
    have et : ht t.result = max (ht (x 0 i)) (ht (x 1 i))+1 := by
      unfold t
      rw [binary_ht]
      change max (ht ai) (ht b.result)+1 = _
      rw [ea,show ht b.result = _ from reg_ht ..,eb]
    have ut := et.le.trans (Nat.add_le_add_right (max_le hi hj) 1)
    have ht' : Track t u := checked _ _ _ _ (ut.trans (by omega))
    have htr : Track tr u := reg_ok _ _ (ut.trans (by omega))
    have htt : Track (t.follow tr) u := ht'.follow htr
    have v := (htt.old ai).trans ea
    have hn : Track na u := inv_ok _ _ ((Nat.add_le_add_right (v.le.trans hi) 1).trans (by omega))
    have en : ht na.result = ht (x 0 i)+1 := (inv_ht ..).trans (congrArg (· + 1) v)
    have hp : Track pre u := (ha.follow hb).follow (ht'.follow (htr.follow hn))
    have hc : Track cols u ∧ ∀ l, ht (cols.result l) ≤ z+3 := by
      unfold cols
      apply tab _ _ _ _ _ (fun _ w => w ≤ z+3)
      intro b l hl o
      have eq : ht (l ((t.follow (tr.follow na)).keep ai)) = ht (x 0 i) :=
        (hl _).trans (((ht'.follow (htr.follow hn)).old ai).trans ea)
      obtain ⟨h,ec⟩ := cross_path A i (j o) (ne o) (l ((t.follow (tr.follow na)).keep ai))
        (l na.result) (l (pre.keep (x 1 (j o)))) (l (pre.keep (r (slot i _ (ne o)))))
        (z := z) (eq.le.trans hi) ((hl _).trans (en.trans (congrArg (· + 1) eq.symm)))
        (by rw [hl,hp.old]; exact hx ..) (by rw [hl,hp.old,hr]) (show z+3 ≤ u by omega)
      exact ⟨h,ec.le.trans (Nat.add_le_add_right (max_le (eq.le.trans hi)
        (((hl _).trans (hp.old _)).le.trans (hx ..))) _)⟩
    obtain ⟨htc,bound⟩ := hc
    have ed : ht (cols.keep diag) = max (ht (x 0 i)) (ht (x 1 i))+1 :=
      (htc.old diag).trans ((hn.old tr.result).trans ((reg_ht ..).trans et))
    obtain ⟨h,l,up⟩ := fold (A.safe (.out i)) (cols.keep diag) f cols.result
      (z := z+3) (ed.le.trans (by omega)) bound (show z+3+m ≤ u by omega)
    have res : Track y u := hp.follow (htc.follow h)
    refine ⟨⟨res.old,res.bound⟩,?_,up.trans (by omega)⟩
    refine le_trans ?_ ((Nat.add_le_add_right ed.ge m).trans l)
    omega

end Masking.PINIConv.Heights
