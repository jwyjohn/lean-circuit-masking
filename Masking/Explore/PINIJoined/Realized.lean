/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactComparison
public import Masking.Explore.PINIMixed.Joined

/-!
# Comparisons with a single conversion circuit

Realize the conversion network once. The same circuit witnesses the two
cost comparisons, the tape bijection, correctness and PINI at every order.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIMixed

/-- Compare both prefix adders with one circuit using the specified B2A twice
and the prefix CGV conversion once. -/
theorem prefix_conversion_circuit {n k : ℕ} (B : ConvCircuit n k)
    (hw : B.WellFormed) (hc : B.Complete) (hi : (Conv.ofCircuit B).IsB2A)
    (hp : IsPINI (B.toGadget (wordInterp k)) (n - 1)) :
    let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit (ksCgvA2B n k))
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧ c.size = 2 * B.size + n + (ksCgvA2B n k).size ∧
      c.randCount = 2 * B.randCount + (ksCgvA2B n k).randCount ∧
      (∃ e : (Fin c.randCount → BitVec k) ≃ N.toNetwork.Rand,
        ∀ x r, (c.toGadget (wordInterp k)).output x r = (N.gadget adderOut).output x (e r)) ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) ∧
      ∀ d ∈ [ksPiniAdd n k, compactAdd n k], d.size < c.size ∧ d.randCount ≤ c.randCount ∧
        (d.randCount < c.randCount ↔ 2 ≤ n ∨ 0 < B.randCount) := by
  intro N
  have ha := ksCgvA2B_cell n k
  obtain ⟨c, w, g, r, ⟨e, ho⟩, p⟩ := convAdder_realizable hw hc ha.wf ha.complete
  have hg := g.trans (convAdder_gates _ _)
  have hr := r.trans (convAdder_rands _ _)
  refine ⟨c, w, hg, hr, ⟨e, ho⟩, fun t => p t (convAdder_cells_isPINI
    (hp.each_order t) (ha.pini t)), ?_, fun d hd => ?_⟩
  · intro x ρ i
    rw [ho]
    exact convAdder_implements hi ha.correct x (e ρ) i
  rw [hg, hr, Conv.ofCircuit_gates, Conv.ofCircuit_gates, Conv.ofCircuit_rands,
    Conv.ofCircuit_rands]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ksPiniAdd_vs_conversion n k _ _
  · exact compactAdd_vs_conversion n k _ _

/-- Both linear adders save gates against the same realized Coron and CGV
network. They save random words exactly from two shares. -/
theorem linear_conversion_circuit (n k : ℕ) :
    let N := coronCgvAdder n k
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧ c.size = N.gates ∧ c.randCount = N.rands ∧
      (∃ e : (Fin c.randCount → BitVec k) ≃ N.toNetwork.Rand,
        ∀ x r, (c.toGadget (wordInterp k)).output x r = (N.gadget adderOut).output x (e r)) ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) ∧
      ∀ d ∈ [piniAdd n k, carryAdd n k], d.size < c.size ∧ d.randCount ≤ c.randCount ∧
        (d.randCount < c.randCount ↔ 2 ≤ n) := by
  intro N
  have hb := coronB2A_cell n k
  have hn : N.Realizable adderOut :=
    convAdder_realizable (A := cgvA2B n k) hb.wf hb.complete
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cgvA2B_buildOk n k))
      (MaskedCircuit.complete_build _ _ _ _ _ _)
  obtain ⟨c, w, g, r, ⟨e, ho⟩, p⟩ := hn
  refine ⟨c, w, g, r, ⟨e, ho⟩, fun t => p t (convAdder_cells_isPINI
    (hb.pini t) (Conv.cgv_isPINI n k t)), ?_, fun d hd => ?_⟩
  · intro x ρ i
    rw [ho]
    exact coronCgvAdder_implements n k x (e ρ) i
  rw [g, r]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact piniAdd_vs_coronCgvAdder n k
  · exact carryAdd_vs_coronCgvAdder n k

end Masking.PINIJoined
