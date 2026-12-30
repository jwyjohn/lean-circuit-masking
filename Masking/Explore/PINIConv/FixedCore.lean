/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FixedWires

/-!
# Dependence of every gate of a direct merge on its two operands and tape
-/

@[expose] public section

namespace Masking.PINIConv.Fixed

open Word BCZ CGV PINIJoined PINIModQ

variable {k N base : ℕ} {x y : Words N k} {s : Word.State k N} {xs ys : List WireId}

private def Table (x y : Words N k) (s : Word.State k N)
    (t : List ((ℕ × ℕ) × WireId)) :=
  ∀ p w, t.lookup p = some w → EqAt x y s w

private theorem cons {t : List ((ℕ × ℕ) × WireId)} {w : WireId} (p : ℕ × ℕ)
    (hw : EqAt x y s w) (h : Table x y s t) : Table x y s ((p,w)::t) := by
  intro q v hv
  by_cases eq : q = p
  · simp [eq] at hv
    exact hv ▸ hw
  have e : (q == p) = false := by simp [eq]
  exact h _ _ (by simpa [List.lookup,e] using hv)

private theorem pairs (a : Equal x y s xs) (b : Equal x y s ys) (l : List (ℕ × ℕ)) :
    Check base x y s (iswPairsM base xs ys l) (Table x y) := by
  induction l generalizing s with
  | nil => rw [iswPairsM]; exact ret (by simp [Table])
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    rw [iswPairsM]
    refine (get a i).bind fun _ _ p₁ ai => ?_
    refine (get (p₁.list a) j).bind fun _ _ p₂ aj => ?_
    have p := p₁.trans p₂
    refine (get (p.list b) i).bind fun _ _ p₃ bi => ?_
    refine (get ((p.trans p₃).list b) j).bind fun _ _ p₄ bj => ?_
    refine (fresh _).bind fun _ _ p₅ r => ?_
    have q := (p₃.trans p₄).trans p₅
    refine (and ((p₂.trans q).keep ai) (p₅.keep bj)).bind fun _ _ p₆ t => ?_
    refine (xor (p₆.keep r) t).bind fun _ _ p₇ u => ?_
    have z := p₆.trans p₇
    refine (and ((q.trans z).keep aj) (((p₄.trans p₅).trans z).keep bi)).bind fun _ _ p₈ v => ?_
    refine (xor (p₈.keep u) v).bind fun _ _ p₉ w => ?_
    have d := z.trans (p₈.trans p₉)
    have e := (p.trans q).trans d
    refine (ih (e.list a) (e.list b)).bind fun _ _ pt h => ?_
    exact ret (cons _ (pt.keep (d.keep r)) (cons _ (pt.keep w) h))

private theorem mul (a : Equal x y s xs) (b : Equal x y s ys) :
    Check base x y s (iswMulM base xs ys) (Equal x y) := by
  unfold iswMulM
  refine (pairs a b _).bind fun _ _ p ht => ?_
  apply map
  intro i hi _ q
  refine (get ((p.trans q).list a) i).bind fun _ _ u ai => ?_
  refine (get (((p.trans q).trans u).list b) i).bind fun _ _ v bi => ?_
  refine (and (v.keep ai) bi).bind fun _ _ r h => ?_
  apply fold h
  intro j hj
  obtain ⟨l,_,hl⟩ := List.mem_filterMap.mp hj
  exact (((q.trans u).trans v).trans r).keep (ht _ _ hl)

private theorem xors (a : Equal x y s xs) (b : Equal x y s ys) :
    Check base x y s (xorSharesM xs ys) (Equal x y) := by
  unfold xorSharesM
  apply map
  intro i hi _ h
  exact xor (h.keep (a _ (List.of_mem_zip hi).1)) (h.keep (b _ (List.of_mem_zip hi).2))

private theorem shifts (a : Equal x y s xs) (i : ℕ) :
    Check base x y s (shlSharesByM i xs) (Equal x y) := by
  unfold shlSharesByM
  exact map _ _ fun _ hi _ h => shl (h.keep (a _ hi)) _

/-- Matching all the operand wires and allocated masks fixes every gate of the refresh. -/
theorem refresh (a : Equal x y s xs) :
    Check base x y s (rowRefreshM base xs) (Equal x y) := by
  let n := xs.length
  let z := n*(n-1)/2
  let u := (freshRands (σ := wordSignature k) base z s).2
  let f := refreshRowM (k := k) (N := N) n (base+s.nextRand) xs
  let t := ((List.range n).mapM f u).2
  intro ok room tail
  change base+t.nextRand ≤ N at room
  change Tail base x y s t at tail
  have prev := before ((List.range n).mapM f) u (base := N-t.nextRand) ok
    (show N-t.nextRand+t.nextRand ≤ N by omega)
  have hu : u.nextRand = s.nextRand+z := rfl
  have le : u.nextRand ≤ t.nextRand := by omega
  have p : Pass x y s u :=
    ⟨⟨0,z,0,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩,fun _ lo up => (not_lt_of_ge lo up).elim⟩
  have h : Check base x y u ((List.range n).mapM f) (Equal x y) := by
    apply map
    intro i hi _ q
    unfold f refreshRowM
    refine (get ((p.trans q).list a) i).bind fun _ _ _ ha => ?_
    apply fold ha
    intro w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    simp at hj
    have il := List.mem_range.mp hi
    have lt : pairOffset n i j < n*(n-1)/2 := by
      rw [← CGV.pairs_length,pairOffset]
      exact List.idxOf_lt_length_of_mem (ISW.mem_pairs.mpr ⟨by omega,max_lt il hj.1⟩)
    have top : base+s.nextRand+pairOffset n i j < base+t.nextRand := by
      change pairOffset n i j < z at lt
      omega
    have lt' := top.trans_le room
    refine ⟨lt'.trans_le (Nat.le_add_right _ _),?_⟩
    rw [valAt_input _ _ _ lt',valAt_input _ _ _ lt']
    exact tail _ (Nat.le_add_right _ _) top
  obtain ⟨q,b⟩ := h ok room (fun i hi => tail i (by omega))
  exact ⟨p.trans q,b⟩

private theorem gen (a : Equal x y s xs) (b : Equal x y s ys) (i : ℕ) :
    Check base x y s (ksGenM base i xs ys) (Equal x y) := by
  unfold ksGenM
  refine (shifts b i).bind fun _ _ p h => ?_
  refine (mul (p.list a) h).bind fun _ _ q g => ?_
  exact xors ((p.trans q).list b) g

private theorem prop (a : Equal x y s xs) (i : ℕ) :
    Check base x y s (compactPropM base i xs) (Equal x y) := by
  unfold compactPropM
  refine (shifts a i).bind fun _ _ p h => ?_
  refine (refresh h).bind fun _ _ q r => ?_
  exact mul ((p.trans q).list a) r

private theorem loop (a : Equal x y s xs) (b : Equal x y s ys) (m i : ℕ) :
    Check base x y s (compactLoopM base m i xs ys) (Equal x y) := by
  induction m generalizing s xs ys i with
  | zero => rw [compactLoopM]; exact gen a b i
  | succ m ih =>
    rw [compactLoopM]
    refine (gen a b i).bind fun _ _ p g => ?_
    refine (prop (p.list a) i).bind fun _ _ q z => ?_
    exact ih z (q.list g) _

private theorem sparse (a : Equal x y s xs) (b : Equal x y s ys) (m : ℕ) :
    Check base x y s (Direct.propagate m xs ys) (Equal x y) := by
  unfold Direct.propagate
  have u : Equal x y s (xs.drop m) := fun _ h => a _ (List.mem_of_mem_drop h)
  have v : Equal x y s (ys.drop m) := fun _ h => b _ (List.mem_of_mem_drop h)
  refine (xors u v).bind fun _ _ p h => ?_
  apply ret
  intro i hi
  exact (List.mem_append.mp hi).elim
    (fun l => p.keep (a i (List.mem_of_mem_take l))) (h i)

/-- The direct adder never reads unrelated earlier wires. -/
theorem core {op : Direct.Core k} (kind : op = Direct.dense k ∨ op = Direct.sparse k)
    (a : Equal x y s xs) (b : Equal x y s ys) (m : ℕ) :
    Check base x y s (op.run base m xs ys) (Equal x y) := by
  have mid (f : BuildM (wordSignature k) N (List WireId))
      (init : Check base x y s f (Equal x y)) :
      Check base x y s (do
        let ps ← f
        let gs ← iswMulM base xs ys
        let ds ← compactLoopM base (ksRounds k-1) 1 ps gs
        let cs ← shlSharesM ds
        xorSharesM ps cs) (Equal x y) := by
    refine init.bind fun _ _ p hp => ?_
    refine (mul (p.list a) (p.list b)).bind fun _ _ q hg => ?_
    refine (loop (q.list hp) hg _ _).bind fun _ _ r hd => ?_
    refine (shifts hd 1).bind fun _ _ t hc => ?_
    exact xors (((q.trans r).trans t).list hp) hc
  rcases kind with rfl | rfl
  · exact mid _ (xors a b)
  · exact mid _ (sparse a b m)

end Masking.PINIConv.Fixed
