/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecProgram

/-!
# Embedding a circuit in a larger word program

An input port of the callee reads an old wire or a coordinate of the new
tape block. Assume a port for every random coordinate. Every gate and
every new random port has a corresponding probe in the callee. Its
outputs can also name old wires.
-/

@[expose] public section

namespace Masking.PINIConv.Rec

open Cslib.Circuits Word BCZ Coron CGV

variable {n k N base : ℕ} {s t : Word.State k N} {xs ys : List WireId}

private theorem count_append {G m g : ℕ} (p : Program (wordSignature k) N G)
    (inp : Fin m → Wire N G) (q : Program (wordSignature k) m g)
    (f : (wordSignature k).Op → Bool) :
    countOps (appendProgram p inp q) f = countOps p f + countOps q f := by
  induction q with
  | empty => rfl
  | gate q line ih =>
    rw [appendProgram, countOps_gate, ih, countOps_gate, Nat.add_assoc]
    rfl

private theorem old_id {G g : ℕ} (w : Wire N G) :
    Wire.toId (oldWire g w) = Wire.toId w := by cases w <;> rfl

private theorem append_step {m g : ℕ} (s : Word.State k N) (inp : Fin m → Wire N s.size)
    (q : Program (wordSignature k) m g) (r : ℕ) :
    Step s ⟨s.size + g, appendProgram s.program inp q, s.ok, s.nextRand + r⟩ g r
      (countOps q (fun op => !op.IsXorAffine)) := by
  refine ⟨rfl, rfl, count_append _ _ _ _, rfl, fun x j hj => ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr hj)
  have he : resolve N (s.size + g) j = some (oldWire g w) := by
    rw [← toId_of_resolve hw, ← old_id (g := g), resolve_toId]
  simp only [valAt, he, hw, Option.elim_some]
  exact appendProgram_trace_old _ _ _ _ _ _

/-- Input and tape of the callee at a fixed valuation of the surrounding program. -/
def value (base : ℕ) (c : Circuit n k) (s : Word.State k N) (xs : List WireId)
    (w : Option (Wire c.inputCount c.size)) (x : Words N k) : BitVec k :=
  (c.toGadget (wordInterp k)).wire w (fun _ => ports n s xs x) (masks c.randCount base s x)

/-- A call uses a separate random block. Each new gate or random probe
has a corresponding callee wire. -/
structure Trace (base : ℕ) (c : Circuit n k) (s t : Word.State k N) (xs ys : List WireId) :
    Prop where
  /-- The costs add exactly. -/
  step : Step s t c.size c.randCount c.xorNonlinearCount
  /-- The returned list has the declared length. -/
  len : ys.length = n
  /-- Each output names a valid wire. -/
  valid : Valid t ys
  /-- Output positions agree with the callee. -/
  out : ∀ x j, ports n t ys x j = value base c s xs (c.out 0 j) x
  /-- Each new probe corresponds to a callee wire. -/
  probe : ∀ w, Region base s t w → ∃ i, ∀ x, valAt t x w = value base c s xs i x

/-- Run a well-formed circuit with a port for every random coordinate.
The input wires must be known, with the stated length and enough tape. -/
theorem run_call (c : Circuit n k) (hc : c.WellFormed) (hr : ReadsRands c)
    (hx : Known base s xs) (lx : xs.length = n) (room : base + s.nextRand + c.randCount ≤ N) :
    ∃ ys t, call base c xs s = (ys, t) ∧ Trace base c s t xs ys := by
  have hi (i) : (resolve N s.size (source base c xs s i)).isSome := by
    apply (resolve_isSome_iff _ _ _).mpr
    unfold source
    split
    · exact read_valid hx.valid lx _
    · rename_i j _
      exact (Nat.add_lt_add_left j.isLt _).trans_le (room.trans (Nat.le_add_right _ _))
  let inp i := (resolve N s.size (source base c xs s i)).get (hi i)
  let out j := appWire inp ((c.out 0 j).get (hc 0 j))
  let ys := List.ofFn fun j => Wire.toId (out j)
  let t : Word.State k N :=
    ⟨s.size + c.size, appendProgram s.program inp c.program, s.ok, s.nextRand + c.randCount⟩
  have ht : Step s t c.size c.randCount c.xorNonlinearCount := append_step s inp c.program _
  have he (w : Wire c.inputCount c.size) (x : Words N k) :
      valAt t x (Wire.toId (appWire inp w)) = value base c s xs (some w) x := by
    have hv : (fun i => s.program.trace (wordInterp k) x (inp i)) =
        c.inputVec (fun _ => ports n s xs x) (masks c.randCount base s x) := by
      funext i
      have h : resolve N s.size (source base c xs s i) = some (inp i) :=
        (Option.some_get (hi i)).symm
      calc
        _ = valAt s x (source base c xs s i) := by rw [valAt, h]; rfl
        _ = _ := by unfold source MaskedCircuit.inputVec; cases c.src i <;> rfl
    simp only [valAt, t, resolve_toId, Option.elim_some, appendProgram_trace_new, hv]
    rfl
  refine ⟨ys, t, ?_, ht, List.length_ofFn, ?_, ?_, ?_⟩
  · unfold call
    rw [dite_eq_left ⟨hi, hc 0, lx, room⟩]
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    apply (resolve_isSome_iff _ _ _).mp
    rw [resolve_toId]
    rfl
  · intro x j
    have hj : j.val < ys.length := by simp [ys]
    rw [ports, ← List.getElem_eq_getD (h := hj)]
    simp only [ys, List.getElem_ofFn, Fin.eta, out, he, Option.some_get]
  · intro w hw
    rcases region_cases ht hw with ⟨lo, hi'⟩ | ⟨j, rfl⟩
    · rw [ht.size] at hi'
      rw [← Nat.add_assoc] at hi'
      let g : Fin c.size := ⟨w - (N + s.size), (Nat.sub_lt_iff_lt_add' lo).mpr hi'⟩
      have e : Wire.toId (appWire inp (.gate g)) = w := by
        change N + (s.size + (w - (N + s.size))) = w
        omega
      exact ⟨some (.gate g), fun x => e ▸ he (.gate g) x⟩
    · obtain ⟨i, hi'⟩ := hr j
      refine ⟨some (.input i), fun x => ?_⟩
      rw [ht.old _ _ (by have := j.isLt; omega)]
      exact (c.toGadget_wire_input_rand (wordInterp k) (fun _ => ports n s xs x)
        (masks c.randCount base s x) i j hi').symm

variable {c : Circuit n k}

/-- Future random coordinates cannot affect the output of a call. -/
theorem Trace.known (h : Trace base c s t xs ys) (hx : Known base s xs)
    (lx : xs.length = n) (room : base + s.nextRand + c.randCount ≤ N) :
    Known base t ys := by
  refine known_of_read h.valid h.len fun x y hxy i => ?_
  change ports n t ys x i = ports n t ys y i
  have he : ports n s xs x = ports n s xs y := funext (hx.read lx (hxy.mono h.step))
  rw [h.out, h.out, value, value, he, past_masks h.step (by rw [h.step.rand, ← Nat.add_assoc]; exact room) hxy]

/-- Correctness of a call holds for every tape of the surrounding program. -/
theorem Trace.decode (h : Trace base c s t xs ys) {E F : Encoding n (BitVec k)}
    (hc : Implements (c.toGadget (wordInterp k)) E F (fun u => u)) (x : Words N k) :
    F.decode (ports n t ys x) = E.decode (ports n s xs x) := by
  rw [funext (h.out x)]
  exact hc (fun _ => ports n s xs x) (masks _ base s x) 0

end Masking.PINIConv.Rec
