/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Program

/-!
# Values of lists of wires

The lemmas give the XOR of the values of a list of wires. The proofs about the conversion of
Coron (CHES 2017) use them. The lemma `Masking.Coron.output_read` gives the value of one output
share of a circuit.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word BCZ

variable {k N base n : ℕ}

/-- The XOR of the values of the wires in a list. -/
def total (s : Word.State k N) (xs : List WireId) (x : Fin N → BitVec k) : BitVec k :=
  (xs.map (valAt s x)).foldr (· ^^^ ·) 0

/-- Move the start value of a fold with XOR to the end. -/
theorem foldr_xor (xs : List (BitVec k)) (z : BitVec k) :
    xs.foldr (· ^^^ ·) z = xs.foldr (· ^^^ ·) 0 ^^^ z := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.foldr_cons, ih, List.foldr_cons, BitVec.xor_assoc]

/-- The values of the ports as a list. -/
theorem ports_list (s : Word.State k N) (xs : List WireId) (hl : xs.length = n)
    (x : Fin N → BitVec k) : List.ofFn (ports n s xs x) = xs.map (valAt s x) := by
  apply List.ext_getElem (by simp [hl])
  intro i _ hi
  rw [List.length_map] at hi
  simp only [List.getElem_ofFn, List.getElem_map, ports, ← List.getElem_eq_getD (h := hi)]

/-- The XOR of the values of a list is the XOR of its ports. -/
theorem total_eq (s : Word.State k N) (xs : List WireId) (hl : xs.length = n)
    (x : Fin N → BitVec k) : total s xs x = xorSum (ports n s xs x) := by
  rw [total, ← ports_list s xs hl]
  rfl

/-- The XOR of the values of two lists. -/
theorem total_append (s : Word.State k N) (xs ys : List WireId) (x : Fin N → BitVec k) :
    total s (xs ++ ys) x = total s xs x ^^^ total s ys x := by
  rw [total, List.map_append, List.foldr_append, foldr_xor]
  rfl

/-- A longer program does not change the XOR of the values of old wires. -/
theorem total_keep {s t : Word.State k N} {g r d : ℕ} {xs : List WireId} (h : Step s t g r d)
    (hx : Valid s xs) (x : Fin N → BitVec k) : total t xs x = total s xs x := by
  rw [total, h.map hx]
  rfl

/-- A longer program does not change the values of old ports. -/
theorem keep_ports {s t : Word.State k N} {g r d : ℕ} {xs : List WireId}
    (h : Step s t g r d) (hx : Valid s xs) (hl : xs.length = n) (x : Fin N → BitVec k) :
    ports n t xs x = ports n s xs x := by
  apply List.ofFn_injective
  rw [ports_list _ _ hl, ports_list _ _ hl, h.map hx]

/-- The value of one output share of a circuit is the value of its wire in the program. This is
`Masking.Word.output_list` for one index. -/
theorem output_read {m o r : ℕ} {body : BuildM (wordSignature k) (m * n + r) (List (List WireId))}
    {ds : List WireId} {t : Word.State k (m * n + r)} (e : body.run' = ([ds], t))
    (hl : ds.length = o) (x : Fin m → Words n k) (ρ : Words r k) (p : Fin 1) (i : Fin o) :
    ((MaskedCircuit.build m n o 1 r body).toGadget (wordInterp k)).output x ρ p i =
      BCZ.read t ds (inputs x ρ) i := by
  have hi : i.val < ds.length := i.isLt.trans_eq hl.symm
  have h := congrArg (fun l => l[i.val]?) (output_list e hl x ρ p)
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some] at h
  refine (Option.some.inj h).trans ?_
  unfold BCZ.read
  rw [← List.getElem_eq_getD (h := hi)]

end Masking.Coron
