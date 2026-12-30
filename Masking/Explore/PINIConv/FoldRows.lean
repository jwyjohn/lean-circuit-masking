/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FoldTree
public import Masking.Explore.PINIMixed.RegisteredRefresh

/-!
# A complete refresh with balanced XORs of the incident masks

The final gate of each row reads the input share and the root of its mask tree.
The circuit uses the unordered pair allocation of the interval construction.
-/

@[expose] public section

namespace Masking.PINIConv.FoldTree

open Cslib.Circuits Word BCZ Coron CGV PINIMixed.Pipeline
open Product (pairs slot)
open Recombine (fresh matrix)

variable {k m : ℕ}

/-- Number of input ports at m+1 shares. -/
abbrev ports (m : ℕ) := 1*(m+1) + pairs (m+1)

/-- List the other indices by putting the diagonal first and omitting it. -/
def col (i : Fin (m+1)) (j : Fin m) := Equiv.swap 0 i j.succ

/-- An incident pair has two distinct endpoints. -/
theorem ne (i : Fin (m+1)) (j : Fin m) : i ≠ col i j := fun h =>
  Fin.succ_ne_zero j ((Equiv.swap 0 i).injective (h.symm.trans (Equiv.swap_apply_left _ _).symm))

/-- One input identifier for each incident mask. -/
def ids (i : Fin (m+1)) :=
  List.ofFn fun j : Fin m => randId 1 (m+1) (slot i (col i j) (ne i j))

/-- Reduce the masks first. The share enters only the last XOR. -/
def row (i : Fin (m+1)) : BuildM (wordSignature k) (ports m) WireId := do
  let r ← tree m (ids i)
  Word.xor (shareId (m+1) 0 i) r

/-- Reserve all pairs and emit one row per input. -/
def body (m k : ℕ) : BuildM (wordSignature k) (ports m) (List (List WireId)) := do
  let _ ← freshRands (randId 1 (m+1) 0) (pairs (m+1))
  let ys ← (List.finRange (m+1)).mapM row
  pure [ys]

/-- The balanced refresh at m+1 shares. The mask tree requires positive m. -/
def circuit (m k : ℕ) : Rec.Circuit (m+1) k :=
  MaskedCircuit.build 1 (m+1) (m+1) 1 (pairs (m+1)) (body m k)

private def start (m k : ℕ) : Word.State k (ports m) :=
  {BuildState.empty _ _ with nextRand := pairs (m+1)}

private def val (i : Fin (m+1)) (x : Words (ports m) k) :=
  valAt (start m k) x (shareId (m+1) 0 i) ^^^ total (start m k) (ids i) x

private def Agree (i : Fin (m+1)) (x y : Words (ports m) k) :=
  valAt (start m k) x (shareId (m+1) 0 i) = valAt (start m k) y (shareId (m+1) 0 i) ∧
    ∀ j ∈ ids i, valAt (start m k) x j = valAt (start m k) y j

private theorem row_value (i : Fin (m+1)) (x : Fin 1 → Words (m+1) k) (r : Tape k (pairs (m+1))) :
    val i (inputs x r) = fresh (x 0) r i := by
  unfold val total ids fresh
  have h : valAt (start m k) (inputs x r) (shareId (m+1) 0 i) = x 0 i :=
    valAt_share (start m k) x r 0 i
  rw [h,List.map_ofFn,← xorSum_comp_equiv _ (Equiv.swap 0 i),xorSum_succ]
  simp [matrix,xorSum]
  apply congrArg (List.foldr (· ^^^ ·) 0)
  apply congrArg List.ofFn
  funext j
  rw [dite_eq_right (show i ≠ Equiv.swap 0 i j.succ from ne i j)]
  exact valAt_rand _ _ _ _

private theorem rows (hm : 0 < m) (k : ℕ) :
    ∃ ys t, (body m k).run' = ([ys],t) ∧ Step (start m k) t ((m+1)*m) 0 0 ∧
      Valid t ys ∧ ys.length = m+1 ∧
      (∀ x r, ys.map (valAt t (inputs x r)) = List.ofFn (fresh (x 0) r)) ∧
      ∀ w, ports m ≤ w → w < ports m+t.size →
        ∃ i : Fin (m+1), ∀ x y, Agree i x y → valAt t x w = valAt t y w := by
  let u := start m k
  have each (i : Fin (m+1)) (_ : i ∈ List.finRange (m+1))
      (s : Word.State k (ports m)) (g d) (hs : Step u s g 0 d) :
      ∃ b t, row i s = (b,t) ∧ Step s t m 0 0 ∧ b < ports m+t.size ∧
        (∀ x, valAt t x b = val i x) ∧ ∀ w, ports m+s.size ≤ w → w < ports m+t.size →
          ∀ x y, Agree i x y → valAt t x w = valAt t y w := by
    have hi : shareId (m+1) 0 i < ports m + u.size := by
      simp only [shareId,Nat.mul_zero,Nat.zero_add,ports,Nat.one_mul]
      exact i.isLt.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have rs : Valid u (ids i) := by
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact (Nat.add_lt_add_left (slot i (col i j) (ne i j)).isLt _).trans_le
        (Nat.le_add_right _ _)
    obtain ⟨b,v,ev,hv,hb,vb,wb⟩ := run m hm s _ (by simp [ids]) (hs.keep rs)
    obtain ⟨t,et,ht,vt⟩ := run_xor v (hv.valid (hs.valid hi)) hb
    have vo (x) : valAt t x (ports m+v.size) = val i x := by
      rw [vt,hv.old _ _ (hs.valid hi),hs.old _ _ hi,vb,total_keep hs rs]
      rfl
    refine ⟨_,_,(bind_run ev).trans et,(hv.trans ht).cast (by omega) rfl rfl,ht.last,vo,?_⟩
    intro w lo up x y h
    by_cases hw : w < ports m + v.size
    · rw [ht.old _ _ hw,ht.old _ _ hw]
      refine wb w lo hw x y fun j hj => ?_
      rw [hs.old _ _ (rs j hj),hs.old _ _ (rs j hj)]
      exact h.2 j hj
    rw [ht.size] at up
    rw [show w = ports m+v.size by omega,vo,vo,val,val,h.1,total,total,List.map_congr_left h.2]
  obtain ⟨ys,t,et,ht,hy,ly,vy,wy⟩ :=
    run_mapGates u (List.finRange (m+1)) row m 0 (fun x i => val i x) Agree each
  refine ⟨ys,t,?_,ht.cast (by simp) rfl (by simp),hy,by simpa using ly,?_,?_⟩
  · have step : (freshRands (σ := wordSignature k) (randId 1 (m+1) 0) (pairs (m+1))
        (BuildState.empty _ (ports m))).2 = u := by
      simp [freshRands,u,start,BuildState.empty]
    change (do
      let ys ← (List.finRange (m+1)).mapM row
      pure [ys]) (freshRands (σ := wordSignature k) (randId 1 (m+1) 0) (pairs (m+1))
        (BuildState.empty _ (ports m))).2 = _
    rw [step]
    exact bind_run et
  · intro x r
    rw [vy,List.map_congr_left (g := fresh (x 0) r) (fun i _ => row_value i x r)]
    simp [List.finRange,Function.comp_def]
  · intro w lo up
    obtain ⟨i,_,h⟩ := wy w (by simpa [u,start,BuildState.empty] using lo) up
    exact ⟨i,h⟩

/-- The builder accepts and emits exactly m XORs per row. -/
theorem valid (hm : 0 < m) (k : ℕ) :
    MaskedCircuit.buildOk 1 (m+1) (m+1) 1 (pairs (m+1)) (body m k) = true ∧
    (circuit m k).size = (m+1)*m := by
  obtain ⟨ys,t,et,ht,hy,ly,_⟩ := rows hm k
  refine ⟨buildOk_single et ht.ok ht.rand hy ly,?_⟩
  change (body m k).run'.2.size = _
  rw [et,ht.size]
  exact Nat.zero_add _

/-- The output vector is the pair refresh with the original tape order. -/
theorem output (hm : 0 < m) (x : Fin 1 → Words (m+1) k) (r : Tape k (pairs (m+1))) :
    ((circuit m k).toGadget (wordInterp k)).output x r 0 = fresh (x 0) r := by
  obtain ⟨ys,t,et,ht,hy,ly,vy,_⟩ := rows hm k
  exact List.ofFn_injective ((output_list et ly x r 0).trans (vy x r))

/-- One input index and its incident tape entries determine each probe. -/
def Local {W : Type} (G : Gadget (Fin 1) (Fin 1) (m+1) (m+1) (BitVec k)
    (Tape k (pairs (m+1))) W) :=
  ∀ w, ∃ i : Fin (m+1), ∀ x y r s, x 0 i = y 0 i → matrix r i = matrix s i →
    G.wire w x r = G.wire w y s

/-- The labels cover input wires, random ports and every emitted gate. -/
theorem labels (hm : 0 < m) (k : ℕ) :
    Local (m := m) ((circuit m k).toGadget (wordInterp k)) := by
  obtain ⟨ys,t,et,ht,hy,ly,vy,wy⟩ := rows hm k
  have trace (x : Fin 1 → Words (m+1) k) (r : Tape k (pairs (m+1))) (w : WireId) :=
    wire_val (o := m+1) (body m k) x r w
  unfold MaskedCircuit.build at trace
  rw [et] at trace
  unfold Local circuit MaskedCircuit.toGadget MaskedCircuit.build
  rw [et]
  rintro (_ | w)
  · exact ⟨0,fun _ _ _ _ _ _ => rfl⟩
  cases w with
  | input a =>
    cases ha : stdSrc 1 (m+1) (pairs (m+1)) a with
    | inl p =>
      obtain ⟨i,j⟩ := p
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨j,fun x y r s hx _ => by
        simp [MaskedCircuit.wireValue,MaskedCircuit.inputVec,ha,hx]⟩
    | inr u =>
      obtain ⟨a,b,ab,bm,e⟩ := HPC2.exists_pair (n := m+1) u.isLt
      let i : Fin (m+1) := ⟨a,ab.trans bm⟩
      let j : Fin (m+1) := ⟨b,bm⟩
      have hij : i ≠ j := fun h => ab.ne (congrArg Fin.val h)
      have h : slot i j hij = u := Fin.ext e
      refine ⟨i,fun x y r s _ hr => ?_⟩
      simp [MaskedCircuit.wireValue,MaskedCircuit.inputVec,ha]
      simpa only [matrix,dite_eq_right hij,h] using congrFun hr j
  | gate j =>
    obtain ⟨i,h⟩ := wy (ports m+j.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left j.isLt _)
    refine ⟨i,fun x y r s hx hr => ?_⟩
    have a : Agree i (inputs x r) (inputs y s) := by
      refine ⟨(valAt_share (start m k) x r 0 i).trans
        (hx.trans (valAt_share (start m k) y s 0 i).symm),fun w hw => ?_⟩
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hw
      have ee : r (slot i (col i l) (ne i l)) = s (slot i (col i l) (ne i l)) := by
        simpa only [matrix,dite_eq_right (ne i l)] using congrFun hr (col i l)
      exact (valAt_rand (start m k) x r _).trans
        (ee.trans (valAt_rand (start m k) y s _).symm)
    have q := h _ _ a
    change valAt t _ (Wire.toId (.gate j)) = valAt t _ (Wire.toId (.gate j)) at q
    have v := (trace x r (Wire.toId (.gate j))).trans
      (q.trans (trace y s (Wire.toId (.gate j))).symm)
    rw [resolve_toId] at v
    exact v

end Masking.PINIConv.FoldTree
