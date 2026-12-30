/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PrefixCalls

/-!
# The direct trees omit a crossing prefix

The argument uses only the decoding requirement of the prefix hypothesis.
It applies even when the stored wire array need not satisfy joint matching.
-/

@[expose] public section

namespace Masking.PINIConv.Grid

open Cslib.Circuits Word BCZ Coron CGV Rec Direct PINILimits

variable {n k a b r : ℕ}

private theorem separate_input (i : Fin (1*(n+1)+r)) (τ : BitVec k → Words r k) (a : ℕ) :
    Separate fun p q => inputs (fun _ : Fin 1 => data n a p q) (τ q) i := by
  unfold inputs
  cases stdSrc 1 (n+1) r i with
  | inr => exact .inr fun _ _ => rfl
  | inl j =>
    by_cases h : j.2.val = 0
    · exact .inl fun _ _ => by simp [data,h]
    exact .inr fun _ _ => by simp [data,h]

private theorem separate_wire {s : Word.State k (1*(n+1)+r)}
    {body : BuildM (wordSignature k) (1*(n+1)+r) (List (List WireId))}
    {ds : List WireId} (e : body.run' = ([ds],s)) (τ : BitVec k → Words r k)
    (h : ∀ i, 1*(n+1)+r ≤ i → i < 1*(n+1)+r+s.size →
      Separate fun p q => valAt s (inputs (fun _ : Fin 1 => data n a p q) (τ q)) i) :
    ∀ w, Separate fun p q =>
      ((MaskedCircuit.build 1 (n+1) (n+1) 1 r body).toGadget (wordInterp k)).wire w
        (fun _ => data n a p q) (τ q) := by
  rintro (_ | w)
  · exact .inl fun _ _ => rfl
  change Wire (1*(n+1)+r) body.run'.2.size at w
  let i := Wire.toId w
  have eq (p q : BitVec k) :
      ((MaskedCircuit.build 1 (n+1) (n+1) 1 r body).toGadget (wordInterp k)).wire (some w)
        (fun _ => data n a p q) (τ q) =
        valAt s (inputs (fun _ : Fin 1 => data n a p q) (τ q)) i := by
    have u := wire_val (o := n+1) body (fun _ : Fin 1 => data n a p q) (τ q) (Wire.toId w)
    rw [resolve_toId] at u
    exact u.trans (congrArg (fun t => valAt t (inputs (fun _ : Fin 1 => data n a p q) (τ q)) i)
      (congrArg Prod.snd e))
  simp only [eq]
  by_cases hi : i < 1*(n+1)+r
  · simp only [valAt_input _ _ _ hi]
    exact separate_input _ _ _
  apply h i (le_of_not_gt hi)
  have b : i < 1*(n+1)+r+body.run'.2.size := by
    unfold i
    cases w with
    | input j => exact j.isLt.trans_le (Nat.le_add_right _ _)
    | gate j => exact Nat.add_lt_add_left j.isLt _
  have len : body.run'.2.size = s.size := by rw [e]
  exact b.trans_eq (congrArg (1*(n+1)+r+·) len)

/-- The first right index has an earlier input and a later right input. -/
theorem node {op : Core k} (sound : op.Sound) (kind : op = dense k ∨ op = sparse k)
    {c : Circuit a k} {d : Circuit b k} (hc : Direct.Child c) (hd : Direct.Child d)
    (zeroOut : ∀ q, ∃ ρ,
      (d.toGadget (wordInterp k)).output (fun _ => right b q) ρ 0 = 0)
    (hn : a+b = n+1) (ha : 1 ≤ a) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (cost : r = c.randCount+d.randCount+Direct.words k (n+1)) :
    ¬ PrefixTape.StoresPrefixes
      ((MaskedCircuit.build 1 (n+1) (n+1) 1 r (op.node (n+1) c d)).toGadget (wordInterp k)) := by
  let N := 1*(n+1)+r
  let base := randId 1 (n+1) 0
  let s := BuildState.empty (wordSignature k) N
  let xs := shareIds (n+1) 0
  have hN : base+r = N := rfl
  have lx : xs.length = n+1 := by simp [xs,shareIds]
  unfold Direct.words at cost
  obtain ⟨l,el,hl,vl⟩ := run_const s 0
  have rl : l.nextRand = 0 := hl.rand
  have hx : Known base l xs := known_shares l 0 (by decide)
  have kl : Known base l (xs.take a) := fun i hi => hx i (List.mem_of_mem_take hi)
  have kr : Known base l (xs.drop a) := fun i hi => hx i (List.mem_of_mem_drop hi)
  have ld : (xs.drop a).length = b := by rw [List.length_drop]; omega
  have lc : (xs.take a).length = a := by rw [List.length_take]; omega
  obtain ⟨us,u,_,eu,hu,ku,lu,_,_⟩ := run_first (z := N) hc (show a ≤ n+1 by omega)
    hl.last vl kl lc (by rw [rl,← hN]; omega)
  have block : u.nextRand+d.randCount ≤ r := by rw [hu.rand,rl,cost]; omega
  have room : base+u.nextRand+d.randCount ≤ N := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left block _).trans_eq hN
  obtain ⟨vs,v,ev,hv⟩ := run_call d hd.wf hd.ports (kr.keep hu) ld room
  have kv := hv.known (kr.keep hu) ld room
  have zv (x) : valAt v x N = 0 := ((hu.trans hv.step).old x _ hl.last).trans (vl x)
  obtain ⟨ds,t,_,et,ht,_,_,_,_⟩ := sound (n := n+1) (a := a) (z := N) (by omega)
    ((hu.trans hv.step).valid hl.last) zv (ku.keep hv.step) kv lu
    (hv.len ▸ hn) (by rw [hv.step.rand,hu.rand,rl,← hN]; omega)
  let body := op.node (N := 1*(n+1)+r) (n+1) c d
  have run : body.run' = ([ds],t) := (bind_run el).trans
    (bind_run ((bind_run eu).trans ((bind_run ev).trans et) :
      op.merge base N (n+1) c d xs l = (ds,t)))
  choose ρ hρ using zeroOut
  let τ := fun q => fill r u.nextRand (ρ q)
  let X := fun p q => inputs (fun _ : Fin 1 => data n a p q) (τ q)
  have fixed (p q) : ports b v vs (X p q) = 0 := by
    funext j
    rw [hv.out,value]
    unfold X τ xs base
    rw [suffix hn ha,masks_fill u block]
    exact congrFun (hρ q) j
  have keep (p q) : Fixed.Pass (X p q) (X p 0) l u ∧ Fixed.Equal (X p q) (X p 0) u us :=
    Fixed.first (z := N) hc kl lc hl.last vl eu hu.rand.symm
      ((Nat.le_add_right _ _).trans room) (hu.ok.trans hl.ok)
      (left (by omega) _ _ _ _ _ _) (tail _ _ _ _ _ (.inl le_rfl))
  refine excludes ha (by omega) hk τ (separate_wire run τ ?_)
  intro j lo up
  change N ≤ j at lo
  change j < N+t.size at up
  change Separate fun p q => valAt t (X p q) j
  by_cases early : j < N+u.size
  · left
    intro p q
    dsimp only
    rw [(hv.step.trans ht).old _ _ early,(hv.step.trans ht).old _ _ early]
    by_cases gate : N+l.size ≤ j
    · exact (keep p q).1.gates j gate early
    have ll : l.size = 1 := hl.size
    have cv : N < N+l.size := hl.last
    rw [show j = N by omega,hu.old _ _ cv,hu.old _ _ cv]
    exact (vl _).trans (vl _).symm
  by_cases mid : j < N+v.size
  · right
    intro p q
    dsimp only
    obtain ⟨w,hw⟩ := hv.probe j (.inl ⟨le_of_not_gt early,mid⟩)
    rw [ht.old _ _ mid,ht.old _ _ mid,hw,hw,value,value]
    unfold X τ xs base
    rw [suffix hn ha,suffix hn ha,masks_fill u block,masks_fill u block]
  left
  intro p q
  have aeq : Fixed.Equal (X p q) (X p 0) v us := by
    intro i hi
    obtain ⟨iv,ie⟩ := (keep p q).2 i hi
    exact ⟨hv.step.valid iv,by rw [hv.step.old _ _ iv,hv.step.old _ _ iv,ie]⟩
  have beq : Fixed.Equal (X p q) (X p 0) v (List.replicate a N ++ vs) := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · rw [List.eq_of_mem_replicate hi]
      exact ⟨(hu.trans hv.step).valid hl.last,(zv _).trans (zv _).symm⟩
    exact Fixed.of_ports hv.valid hv.len ((fixed p q).trans (fixed p 0).symm) i hi
  have z := Fixed.core (base := base) kind aeq beq a
  unfold Fixed.Check at z
  rw [et] at z
  have ok : t.ok = true := ht.ok.trans (hv.step.ok.trans (hu.ok.trans hl.ok))
  have cap : base+t.nextRand ≤ N := by
    refine (Nat.add_le_add_left ?_ _).trans_eq hN
    rw [ht.rand,hv.step.rand,hu.rand,rl,cost]
    omega
  exact (z ok cap (tail _ _ _ _ _ (.inr (.inl (by rw [hv.step.rand]))))).1.gates j
    (le_of_not_gt mid) up

end Masking.PINIConv.Grid
