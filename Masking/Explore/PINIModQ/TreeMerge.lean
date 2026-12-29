/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Expansion
public import Masking.Explore.PINIModQ.Unary

/-!
# Merge of two residue blocks

The modular adder requests a separate set of indices from each expansion.
Each expansion absorbs these requests within its own simulation.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv

variable {n a b k q N base z r : ℕ} {s : Word.State k N} {xs : List WireId}
  {c : Rec.Circuit a k} {d : Rec.Circuit b k}

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, one reduction combines two canonical child
residues on input words below `q`. -/
theorem Represents.append {u v : BitVec k} {as bs : List (BitVec k)}
    (hu : Represents q as u) (hv : Represents q bs v) :
    Represents q (as ++ bs) (conditionalSub q (u + v)) := by
  intro hq hk hx
  have eu := hu hq hk fun x h => hx x (List.mem_append_left _ h)
  have ev := hv hq hk fun x h => hx x (List.mem_append_right _ h)
  rw [conditionalSub_add hq hk _ _ (eu.trans_lt (Nat.mod_lt _ hq)) (ev.trans_lt (Nat.mod_lt _ hq)),
    eu, ev, ← Nat.add_mod, List.map_append, List.sum_append]

/-- A modular merge accepts both child sizes, their own SNI orders and the reduction tape. -/
theorem Block.merge (hc : Block (Represents q) c) (hd : Block (Represents q) d)
    (hn : 0 < n) (hab : a + b = n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + treeWords k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t l, (treeAdder k q).merge base z n c d xs s = (ds, t) ∧
      Step s t (c.size + d.size + (treeAdder k q).nodeGates n - 1) r l ∧
      Known base t ds ∧ ds.length = n ∧
      (∀ x, Represents q (xs.map (valAt s x)) (total t ds x)) ∧
      Rec.Strong base n r s t xs ds := by
  unfold treeWords at cost
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  obtain ⟨us, u, _, eu, hu, ku, lu, vu, su⟩ :=
    hc.expand (show a ≤ n by omega) hz vz left (by rw [List.length_take]; omega) (by omega)
  obtain ⟨vs, v, _, ev, hv, kv, lv, vv, sv⟩ := hd.expand (show b ≤ n by omega)
    (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
    (right.keep hu) (by rw [List.length_drop]; omega) (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨ds, t, _, et, ht, kt, lt, vt, st⟩ := combine_transfer q v us vs (huv.valid hz)
    (fun x => (huv.old _ _ hz).trans (vz x)) (ku.keep hv) kv lu lv (by rw [huv.rand]; omega)
  refine ⟨ds, t, _, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast (by simp only [Rec.Adder.nodeGates, treeAdder]; omega) (by omega) rfl,
    kt, lt, fun x => ?_, fun P O hp h => ?_⟩
  · have value := (vu x).append (vv x)
    rw [hu.map right.valid, ← List.map_append, List.take_append_drop] at value
    rw [vt x hn, total_keep hv ku.valid]
    exact value
  obtain ⟨L, Q, cl, pl, pq, ml⟩ := split_region s u t P hp
  obtain ⟨R, T, cr, pr, pt, mr⟩ := split_region u v t Q pq
  obtain ⟨X, Y, cx, cy, tt⟩ := st T O pt (by omega)
  obtain ⟨B, cb, mb, tb⟩ := sv R Y pr (by omega)
  obtain ⟨A, ca, ma, ta⟩ := su L X pl (by omega)
  have tv := KS.join_pick tb tt mr ku lu X (by rw [Finset.union_comm])
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (by omega), fun j hj => ?_,
    (KS.join_keep ta tv ml B right mb (by rw [Finset.union_comm])).cast (by omega)⟩
  exact (Finset.mem_union.mp hj).elim (fun h => List.mem_of_mem_take (ma j h))
    (fun h => List.mem_of_mem_drop (mb j h))

/-- One initial zero covers padding, addition and reduction at the parent. -/
theorem Block.node (hc : Block (Represents q) c) (hd : Block (Represents q) d)
    (hn : 0 < n) (hab : a + b = n) (cost : r = c.randCount + d.randCount + treeWords k n) :
    Certified (n := n) (r := r) ((treeAdder k q).node n c d)
      (c.size + d.size + (treeAdder k q).nodeGates n - 1)
      (fun x => Represents q (List.ofFn x)) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, l, et, ht, kt, lt, vt, sim⟩ := hc.merge hd hn hab hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) cost (by rw [ur]; exact le_rfl)
  refine ⟨u, t, ds, l, hu, vu, (bind_run eu).trans (bind_run et), ht, kt.valid, lt,
    fun x ρ => ?_, sim⟩
  dsimp only
  rw [← map_shares u x ρ 0]
  exact vt _

end Masking.PINIModQ
