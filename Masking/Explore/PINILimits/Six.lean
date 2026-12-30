/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.SixA
public import Masking.Explore.PINILimits.Seven

/-!
# Six gates for correct two-share 1-PINI conversions in BinaryWord at width at least three

Swap the two input shares to put the first gate in the list of checked
representatives. The argument permits all input layouts and output positions.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Lanes

open TwoBits

private def mirror (f : Fn) : Fn := fun s => f (s.2.1,s.1,s.2.2)

private theorem flip_good {f : Fn} (h : Good f) : Good (mirror f) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t, ht.symm⟩

private theorem flip_path {n : ℕ} {p q s : List Fn} (h : Path n p q)
    (hs : ∀ x ∈ p, mirror x ∈ s) : ∃ t, Path n s t ∧ ∀ x ∈ q, mirror x ∈ t := by
  induction h generalizing s with
  | nil => exact ⟨s, .nil _, hs⟩
  | @cons p q z n hz _ ih =>
    have hn : Next s (mirror z) := by
      obtain ⟨hg,i,x,y,hx,hy,sx,sy,rfl⟩ := hz
      refine ⟨flip_good hg, i, _, _, hs x hx, hs y hy, flip_good sx, flip_good sy, ?_⟩
      fin_cases i <;> rfl
    obtain ⟨t,ht,hm⟩ := ih (s := mirror z :: s) (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hs _ hu))
    exact ⟨t, .cons hn ht, hm⟩

private def port (j : Fin 3) : Fn :=
  match j.val with
  | 0 => fun s => s.1
  | 1 => fun s => s.2.1
  | _ => fun s => s.2.2

private theorem port_mem {f : Fn} (h : f ∈ sources) : ∃ j, f = port j := by
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem representative {z : Fn} (h : Next sources z) :
    code z ∈ firsts ∨ code (mirror z) ∈ firsts := by
  have table : ∀ i j k : Fin 3,
      let w := op i (port j) (port k)
      possible (code w) → code w ∈ firsts ∨ code (mirror w) ∈ firsts := by decide +kernel
  obtain ⟨hg,i,x,y,hx,hy,_,_,rfl⟩ := h
  obtain ⟨j,rfl⟩ := port_mem hx
  obtain ⟨k,rfl⟩ := port_mem hy
  exact table i j k (possible_of_zero _ hg)

/-- No five-step Path from the ports has two Good outputs satisfying Pair. -/
theorem no_five (d : Bool) {q : List Fn} {f g : Fn}
    (hp : Path 5 sources q) (hf : f ∈ q) (hg : g ∈ q)
    (sf : Good f) (sg : Good g) (he : Pair d f g) : False := by
  have test : firsts.all (fourAfter d) = true := by
    cases d
    · exact checked_b2a
    · exact checked_a2b
  cases hp with
  | @cons _ _ z _ hz hp =>
    rcases representative hz with h | h
    · exact exclude (n := 2) (p := z :: sources) (d := d)
        (List.all_eq_true.mp test _ h) hp hf hg sf sg he
    have hsrc : ∀ x ∈ z :: sources, mirror x ∈ mirror z :: sources := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      apply List.mem_cons_of_mem
      obtain ⟨j,rfl⟩ := port_mem hx
      fin_cases j <;> simp only [sources, List.mem_cons, List.not_mem_nil, or_false]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    obtain ⟨t,ht,hm⟩ := flip_path hp hsrc
    apply exclude (n := 2) (p := mirror z :: sources) (d := d)
      (List.all_eq_true.mp test _ h) ht (hm _ hf) (hm _ hg) (flip_good sf) (flip_good sg)
    intro s
    unfold mirror
    rw [he]
    cases d
    · exact BitVec.xor_comm _ _
    · exact add_comm _ _

end Lanes

open PINIConv

variable {k : ℕ}

/-- At width at least three a well-formed correct two-share 1-PINI B2A
in BinaryWord needs six gates or more. The security and correctness
hypotheses are part of the statement. -/
theorem six_le_size_of_binaryWord_b2a (hk : 3 ≤ k) (c : A2BCircuit k)
    (hb : BinaryWord c) (h : IsPINIB2A c) : 6 ≤ c.size := by
  refine Lanes.size_of_no_path (n := 5) hk false _ (fun _ hx => hx)
    (fun hp => Lanes.no_five false hp) c h.1 hb.1 hb.2 ?_ h.2.2 ∅ (by simp)
  intro x t
  have he := h.2.1 x t 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at he
  exact he

/-- At width at least three a well-formed correct two-share 1-PINI A2B
in BinaryWord needs six gates or more. The security and correctness
hypotheses are part of the statement. -/
theorem six_le_size_of_binaryWord_a2b (hk : 3 ≤ k) (c : A2BCircuit k)
    (hb : BinaryWord c) (h : IsPINIA2B c) : 6 ≤ c.size :=
  Lanes.size_of_no_path (n := 5) hk true _ (fun _ hx => hx)
    (fun hp => Lanes.no_five true hp) c h.1 hb.1 hb.2 (A2BCircuit.out_xor_out h.2.1)
      h.2.2 ∅ (by simp)

end Masking.PINILimits
