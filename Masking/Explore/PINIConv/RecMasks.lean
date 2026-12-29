/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecB2AProgram
public import Masking.Explore.PINIConv.RecA2B

/-!
# Adding the arithmetic mask sum

The prefix adder can request both input sharings. With fewer than `n`
probes and output requests in the masked sum, only probes inside
the recursive call can charge a mask word. The recombination proof
counts requests from mask generation and the tail outputs separately.
-/

@[expose] public section

namespace Masking.PINIConv.Rec

open Cslib.Circuits Word BCZ Coron CGV

variable {n k N base : ℕ} {s : Word.State k N} {rs xs : List WireId} {z : WireId}

/-- The value and the two input budgets of the masked sum. -/
structure MaskSum (base n r : ℕ) (s t : Word.State k N) (rs xs ys : List WireId) : Prop where
  /-- Only allocated ports determine the accumulator. -/
  known : Known base t ys
  /-- The accumulator has the original share count. -/
  len : ys.length = n
  /-- Its secret is the original XOR plus the fresh words. -/
  val : ∀ x, total t ys x = total s xs x + (rs.map (valAt s x)).sum
  /-- Output requests can charge Boolean inputs. Only internal probes charge mask words. -/
  sim : ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
    P.card + O.card < n → ∃ (C : Finset (Fin n)) (D : Finset WireId),
      C.card ≤ P.card + O.card ∧ D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ rs) ∧
        Transfer base s t r (pick xs C ∪ D) (P ∪ pick ys O)

/-- Convert the arithmetic list consisting of zero and the masks. Add its
Boolean result to the input with one prefix addition. -/
theorem Adder.run_addMasks {op : Adder k} (sound : op.Sound)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n) (kr : Known base s rs) (lr : rs.length + 1 = n)
    (hr : base + s.nextRand + (recA2BRand n k + ksAddRand n (ksRounds k)) ≤ N) :
    ∃ ys t l, op.addMasks base z n rs xs s = (ys, t) ∧
      Step s t (treeSum op.nodeGates n + op.size n)
        (recA2BRand n k + ksAddRand n (ksRounds k)) l ∧
      MaskSum base n (recA2BRand n k + ksAddRand n (ksRounds k)) s t rs xs ys := by
  have km : Known base s (z :: rs) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨hz, fun x y _ => (vz x).trans (vz y).symm⟩
    · exact kr j h
  have lm : (z :: rs).length = n := lr
  obtain ⟨_, size, child⟩ := a2b_spec sound n
  have rand : (op.a2b n).randCount = recA2BRand n k := rfl
  have room : base + s.nextRand + (op.a2b n).randCount ≤ N := by omega
  obtain ⟨ms, u, eu, hu⟩ := run_call _ child.wf (readsRands_of_complete child.complete) km lm room
  have ku := hu.known km lm room
  have zv (x) := (hu.step.old x _ hz).trans (vz x)
  have room' : base + u.nextRand + ksAddRand n (ksRounds k) ≤ N := by
    rw [hu.step.rand, rand]
    omega
  obtain ⟨ys, t, _, et, ht, kt, lt, vt, st⟩ :=
    sound (hu.step.valid hz) zv (hx.keep hu.step) ku lx hu.len room'
  refine ⟨ys, t, _, (bind_run eu).trans et, (hu.step.trans ht).cast (by rw [size]) rfl rfl,
    kt, lt, ?_, fun P O hp hc => ?_⟩
  · intro x
    have vm : xorSum (ports n u ms x) = ∑ j, ports n s (z :: rs) x j :=
      hu.decode child.correct x
    rw [vt, total_keep hu.step hx.valid, total_eq _ _ hu.len, vm, ← List.sum_ofFn,
      ports_list _ _ lm, List.map_cons, List.sum_cons, vz, zero_add]
  obtain ⟨Q, R, cr, hq, hr', cover⟩ := split_region s u t P hp
  obtain ⟨X, Y, cx, cy, tt⟩ := st R O hr' (by omega)
  obtain ⟨A, _, ca, tu⟩ := hu.sim child.secure km lm room Q Y hq
  let D := (pick (z :: rs) A).erase z
  have sub (j) (hj : j ∈ D) : j ∈ rs := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
    exact (List.mem_cons.mp (pick_mem lm mem)).resolve_left ne
  have tu' : Transfer base s u _ D _ := tu.remove (by
    intro j hj
    by_cases he : j = z
    · exact Or.inr ⟨0, by rw [he]; exact vz⟩
    exact Or.inl (Finset.mem_erase.mpr ⟨he, hj⟩))
  have h := KS.join_pick tu' tt cover hx lx X (by rw [Finset.union_comm])
  have cd : D.card ≤ A.card := Finset.card_erase_le.trans Finset.card_image_le
  have := ca (by omega)
  exact ⟨X, D, by omega, by omega, sub, h.mono (by rw [Finset.union_comm]) Finset.Subset.rfl⟩

end Masking.PINIConv.Rec
