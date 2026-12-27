/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Basis
public import Cslib.Computability.Circuit.Program

/-!
# Reading a table in separate input slots

The word signature has fan in at most two. We bound the number of distinct
input slots that can affect one output, then apply the bound to an indexed
read that must work for every assignment of the table entries.
-/

@[expose] public section

namespace Masking.A2BCostAlt

open Cslib.Circuits

variable {k n g : ℕ}

private theorem cast_injective :
    Function.Injective (Wire.castSucc : Wire n g → Wire n (g+1)) := by
  intro a b
  cases a <;> cases b <;> simp

private theorem cast_ne_last (w : Wire n g) : w.castSucc ≠ .gate (Fin.last g) := by
  cases w <;> simp

private theorem arity_le_two (op : WordOp k) : (wordSignature k).Arity op ≤ 2 := by
  cases op <;> simp

private theorem support_set (p : Program (wordSignature k) n g) (S : Finset (Wire n g)) :
    ∃ T : Finset (Fin n), T.card ≤ S.card + g ∧ ∀ w ∈ S, p.wireSupport w ⊆ T := by
  induction p with
  | empty =>
    let T := Finset.univ.filter (fun i : Fin n => Wire.input i ∈ S)
    refine ⟨T, ?_, ?_⟩
    · have h : T.image (Wire.input (gateCount := 0)) ⊆ S := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hi).2
      have e := Finset.card_le_card h
      rwa [Finset.card_image_of_injective _ (by intro a b h; cases h; rfl)] at e
    · rintro (i | i) hi
      · simp [T, hi]
      · exact Fin.elim0 i
  | @gate g p line ih =>
    let U := Finset.univ.filter (fun w : Wire n g => w.castSucc ∈ S)
    let z : Wire n (g+1) := .gate (Fin.last g)
    have hu : U.image Wire.castSucc ⊆ S.erase z := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_erase.mpr ⟨cast_ne_last v, (Finset.mem_filter.mp hv).2⟩
    have hcard := Finset.card_le_card hu
    rw [Finset.card_image_of_injective _ cast_injective] at hcard
    let A := Finset.univ.image line.wires
    let V := if z ∈ S then U ∪ A else U
    have hv : V.card ≤ S.card + 1 := by
      unfold V
      split
      next hz =>
        have h := Finset.card_erase_add_one hz
        have hA : A.card ≤ 2 := Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_fin]
          exact arity_le_two _)
        exact (Finset.card_union_le _ _).trans (by omega)
      next hz =>
        rw [Finset.erase_eq_of_notMem hz] at hcard
        omega
    obtain ⟨T,hT,ht⟩ := ih V
    refine ⟨T, by omega, fun w => ?_⟩
    induction w using Wire.lastCases with
    | castSucc w =>
      intro hw
      rw [Program.wireSupport_gate_castSucc]
      have hw' : w ∈ U := by simp [U, hw]
      exact ht w (by unfold V; split <;> simp [hw'])
    | last =>
      intro hz i hi
      change z ∈ S at hz
      rw [Program.wireSupport_gate_last] at hi
      obtain ⟨j,hj⟩ := Line.mem_inputSupport.mp hi
      exact ht (line.wires j) (by simp [V, hz, A]) hj

/-- A single wire of a program with `g` gates can use at most `g+1` distinct inputs. -/
theorem support_card (p : Program (wordSignature k) n g) (w : Wire n g) :
    (p.wireSupport w).card ≤ g+1 := by
  obtain ⟨_, h, ht⟩ := support_set p {w}
  exact (Finset.card_le_card (ht w (by simp))).trans (by simpa [Nat.add_comm] using h)

/-- Reading `2 ^ w` separate input slots with a separate address input requires
at least `2 ^ w` gates. The slots have arbitrary values, including repeats. -/
theorem table_read_lower_bound (p : Program (wordSignature k) n g) (z : Wire n g)
    (w : ℕ) (hw : 0 < w) (hwidth : w ≤ k)
    (addr : Fin n) (entry : Fin (2 ^ w) ↪ Fin n) (hd : ∀ j, addr ≠ entry j)
    (read : ∀ (x : Fin n → BitVec k) (j : Fin (2 ^ w)), x addr = BitVec.ofNat k j.val →
      p.trace (wordInterp k) x z = x (entry j)) :
    2 ^ w ≤ g := by
  have hk : 0 < k := by omega
  have ne : (0 : BitVec k) ≠ 1 := by
    intro h
    have e := congrArg (fun b : BitVec k => b.getLsbD 0) h
    simp [hk] at e
  let S := p.wireSupport z
  have mem (j : Fin (2 ^ w)) : entry j ∈ S := by
    by_contra hn
    let x (b : BitVec k) (i : Fin n) := if i = addr then BitVec.ofNat k j.val else b
    let u := x 0
    let v := Function.update u (entry j) (1 : BitVec k)
    have eq := p.trace_congr (wordInterp k) u v z (by
      intro i hi
      have he : i ≠ entry j := fun e => hn (e ▸ hi)
      simp [v, he])
    rw [read u j (by simp [u,x]), read v j (by simp [v,u,x,hd j])] at eq
    exact ne (by simpa [v,u,x, Ne.symm (hd j)] using eq)
  have ha : addr ∈ S := by
    by_contra hn
    have h2 : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
    let i : Fin (2 ^ w) := ⟨0, by omega⟩
    let j : Fin (2 ^ w) := ⟨1, h2⟩
    have hij : entry i ≠ entry j := entry.injective.ne (by simp [i,j])
    let x (b : Fin (2 ^ w)) (l : Fin n) :=
      if l = addr then BitVec.ofNat k b.val else if l = entry j then 1 else 0
    have eq := p.trace_congr (wordInterp k) (x i) (x j) z (by
      intro l hl
      have he : l ≠ addr := fun e => hn (e ▸ hl)
      simp [x, he])
    rw [read (x i) i (by simp [x]), read (x j) j (by simp [x])] at eq
    exact ne (by simpa [x, Ne.symm (hd i), Ne.symm (hd j), hij] using eq)
  have sub : insert addr (Finset.univ.image entry) ⊆ S := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact mem j
  have h := (Finset.card_le_card sub).trans (support_card p z)
  have hn : addr ∉ Finset.univ.image entry := by
    intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    exact hd j hj.symm
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ entry.injective,
    Finset.card_univ, Fintype.card_fin] at h
  omega

end Masking.A2BCostAlt
