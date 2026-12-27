/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Refresh
public import Masking.Gadgets.Coron17.Grouping
public import Masking.Gadgets.Coron17.TwoShares

/-!
# The conversion of Coron (CHES 2017): execution of the program

## Main statements

* `Masking.Coron.run_cm`: the function `C n` meets its cost and keeps the secret.
* `Masking.Coron.run_branch`: the same for one branch of the recursion.
* `Masking.Coron.run_body`: the same for the complete program of the circuit.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word BCZ

variable {k N base n m : ℕ} {z : WireId}

/-! ### The recursive function -/

/-- A branch of the recursion: refresh the shares, XOR the last two shares, call `C n`. -/
def branchM (base : ℕ) (z : WireId) (n : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let us ← refreshLastM base xs
  let us ← compressM us
  coronCM base z n us

/-- The recursive case of the program with named branches. -/
theorem coronCM_succ (s : Word.State k N) (base n : ℕ) (z : WireId) (xs : List WireId) :
    coronCM base z (n + 3) xs s = (do
      let ys ← refreshLastM base (xs ++ [z])
      let y₁ ← getWire ys 0
      let zs ← psiSharesM y₁ (ys.drop 1)
      let as ← branchM base z (n + 2) (ys.drop 1)
      let bs ← branchM base z (n + 2) zs
      groupM as bs : BuildM (wordSignature k) N (List WireId)) s := by
  rw [coronCM]
  simp only [BuildM.bind_apply, branchM]

/-- One step of a program. The explicit proof term keeps the check by the kernel short. -/
theorem bind_run {α β : Type} {f : BuildM (wordSignature k) N α}
    {g : α → BuildM (wordSignature k) N β} {s t : Word.State k N} {a : α} (h : f s = (a, t)) :
    (f >>= g) s = g a t := by
  rw [BuildM.bind_apply, h]

/-- The case of two shares calls the variant of Goubin's conversion. -/
theorem coronCM_two (s : Word.State k N) (base : ℕ) (z a b : WireId) :
    coronCM base z 2 [a, b] s = goubinSNIM base a b s := by
  rw [coronCM]
  exact (bind_run (BuildM.getWire_eq s [a, b] 0 (by simp))).trans
    (bind_run (BuildM.getWire_eq s [a, b] 1 (by simp)))

/-- Run a branch from the runs of its parts. -/
theorem branchM_run {s u v : Word.State k N} {xs ys ws : List WireId}
    (eu : refreshLastM base xs s = (ys, u)) (ev : compressM ys u = (ws, v)) :
    branchM base z n xs s = coronCM base z n ws v :=
  (bind_run eu).trans (bind_run ev)

/-- Run the recursive case from the runs of its parts. -/
theorem coronCM_run {s u v w q t : Word.State k N} {a : WireId} {xs ys zs as bs ds : List WireId}
    (eu : refreshLastM base (xs ++ [z]) s = (a :: ys, u)) (ev : psiSharesM a ys u = (zs, v))
    (ew : branchM base z (n + 2) ys v = (as, w)) (eq : branchM base z (n + 2) zs w = (bs, q))
    (et : groupM as bs q = (ds, t)) : coronCM base z (n + 3) xs s = (ds, t) :=
  (coronCM_succ s base n z xs).trans ((bind_run eu).trans
    ((bind_run (BuildM.getWire_eq u (a :: ys) 0 (by simp))).trans
      ((bind_run ev).trans ((bind_run ew).trans ((bind_run eq).trans et)))))

/-- A call takes `l` valid input wires, returns `n` valid output wires, and has the given costs.
The sum of the outputs equals the XOR of the inputs. The function `C n` has `l = n`. A branch of
the recursion has one more input than outputs. -/
def Runs (k N base : ℕ) (z : WireId) (n g r : ℕ) (l : ℕ)
    (f : List WireId → BuildM (wordSignature k) N (List WireId)) : Prop :=
  ∀ (s : Word.State k N) (xs : List WireId), z < N + s.size → (∀ x, valAt s x z = 0) →
    Valid s xs → xs.length = l → base + s.nextRand + r ≤ N →
    ∃ ds t d, f xs s = (ds,t) ∧ Step s t g r d ∧ Valid t ds ∧ ds.length = n ∧
      ∀ x, (ds.map (valAt t x)).sum = total s xs x

private theorem run_zero : Runs k N base z 0 0 0 0 (coronCM base z 0) := by
  intro s xs _ _ hx hl _
  rw [List.length_eq_zero_iff] at hl
  subst xs
  refine ⟨[], s, 0, ?_, Step.refl s, hx, rfl, fun _ => rfl⟩
  rw [coronCM]
  rfl

private theorem run_one : Runs k N base z 1 0 0 1 (coronCM base z 1) := by
  intro s xs _ _ hx hl _
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨[a], s, 0, ?_, Step.refl s, hx, rfl, fun x => by simp [total]⟩
  rw [coronCM]
  rfl

private theorem run_two : Runs k N base z 2 9 2 2 (coronCM base z 2) := by
  intro s xs _ _ hx hl hr
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  obtain ⟨t, et, ht, vt⟩ := run_goubinSNI s a b (hx a (by simp)) (hx b (by simp)) hr
  refine ⟨[N + s.size + 8, N + s.size + 1], t, 2, (coronCM_two s base z a b).trans et, ht, ?_,
    rfl, fun x => ?_⟩
  · have hs := ht.size
    have h₈ : N + s.size + 8 < N + t.size := by omega
    have h₁ : N + s.size + 1 < N + t.size := by omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h₈
    · exact (List.mem_singleton.mp hj).symm ▸ h₁
  · have h₈ : valAt t x (N + s.size + 8) = _ := vt x 8
    have h₁ : valAt t x (N + s.size + 1) = _ := vt x 1
    rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, h₈, h₁]
    refine (congrArg (· + _) (goubinWires_out _ _ _)).trans ?_
    refine (BitVec.sub_add_cancel _ _).trans ?_
    have cancel (a b r : BitVec k) : a ^^^ r ^^^ (b ^^^ r) = a ^^^ (b ^^^ 0) := by
      calc
        _ = a ^^^ b ^^^ (r ^^^ r) := by ac_rfl
        _ = _ := by simp
    exact cancel _ _ _

private theorem runs_branch {g r : ℕ} (call : Runs k N base z (m + 1) g r (m + 1)
      (coronCM base z (m + 1))) :
    Runs k N base z (m + 1) (2 * (m + 1) + 1 + g) (m + 1 + r) (m + 2)
      (branchM base z (m + 1)) := by
  intro s xs hz vz hx hl hr
  obtain ⟨ys, u, eu, hu, hy, ly, vu, _⟩ :=
    run_refreshLast (base := base) (n := m + 1) s xs hx hl (by omega)
  obtain ⟨ws, v, ev, hv, hw, lw, vv, _⟩ := run_compress (n := m) u ys hy ly
  have huv := hu.trans hv
  obtain ⟨ds, t, d, et, ht, hd, ld, vt⟩ := call v ws (huv.valid hz)
    (fun x => (huv.old _ _ hz).trans (vz x)) hw lw (by rw [huv.rand]; omega)
  refine ⟨ds, t, _, (branchM_run eu ev).trans et, (huv.trans ht).cast rfl (by omega) rfl, hd, ld,
    fun x => ?_⟩
  rw [vt, vv, vu]

private theorem runs_level {g r : ℕ} (branch : Runs k N base z (n + 2) g r (n + 3)
      (branchM base z (n + 2))) :
    Runs k N base z (n + 3)
      (2 * (n + 3) + (2 * (n + 3) + if (n + 3) % 2 = 0 then 1 else 0) + g + g + (n + 1))
      (n + 3 + r + r) (n + 3) (coronCM base z (n + 3)) := by
  intro s xs hz vz hx hl hr
  have hxz : Valid s (xs ++ [z]) := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hx j h
    · exact (List.mem_singleton.mp h).symm ▸ hz
  obtain ⟨ys₀, u, eu, hu, hy₀, ly₀, vu, _⟩ := run_refreshLast (base := base) (n := n + 3) s
    (xs ++ [z]) hxz (by simp [hl]) (by omega)
  cases ys₀ with
  | nil => simp at ly₀
  | cons a ys =>
  have ha : a < N + u.size := hy₀ a (by simp)
  have hy : Valid u ys := fun j hj => hy₀ j (by simp [hj])
  have ly : ys.length = n + 3 := by simpa using ly₀
  obtain ⟨zs, v, ev, hv, hzs, lz, vv, _⟩ := run_psiShares u a ys ha hy ly (by omega)
  have huv := hu.trans hv
  have cv : v.nextRand = s.nextRand + (n + 3) := huv.rand
  obtain ⟨as, w, da, ew, hw, hA, lA, vw⟩ := branch v ys (huv.valid hz)
    (fun x => (huv.old _ _ hz).trans (vz x)) (hv.keep hy) ly (by omega)
  have huw := huv.trans hw
  have cw := hw.rand
  obtain ⟨bs, q, db, eq, hq, hB, lB, vq⟩ := branch w zs (huw.valid hz)
    (fun x => (huw.old _ _ hz).trans (vz x)) (hw.keep hzs) lz (by omega)
  obtain ⟨ds, t, et, ht, hd, ld, vt, _⟩ := run_group (n := n + 1) q as bs (hq.keep hA) hB lA lB
  refine ⟨ds, t, _, coronCM_run eu ev ew eq et,
    ((huw.trans hq).trans ht).cast rfl (by omega) rfl, hd, ld, fun x => ?_⟩
  have e := vu x
  rw [total_append] at e
  have h₁ : total s [z] x = 0 := by simp [total, vz]
  have h₂ : total u (a :: ys) x = valAt u x a ^^^ total u ys x := by
    rw [total, List.map_cons, List.foldr_cons]
    rfl
  have h₃ : total s xs x ^^^ 0 = total s xs x := by simp
  rw [h₁, h₂, h₃] at e
  rw [vt, hq.map hA, vw, vq, total_keep hw hzs, total_keep hv hy, vv, add_comm,
    goubinPhi_add, e]

/-- The function `C n` returns `n` valid wires and meets the cost bounds.
The sum of the outputs equals the XOR of the inputs. -/
theorem run_cm (k N base : ℕ) (z : WireId) (n : ℕ) :
    Runs k N base z n (coronGates n) (coronRand n) n (coronCM base z n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact run_zero
    | 1 => exact run_one
    | 2 => exact run_two
    | n + 3 =>
      have h := runs_level (runs_branch (ih (n + 2) (by omega)))
      have hg : coronGates (n + 3) =
          2 * (n + 3) + (2 * (n + 3) + if (n + 3) % 2 = 0 then 1 else 0) +
            (2 * (n + 1 + 1) + 1 + coronGates (n + 2)) +
            (2 * (n + 1 + 1) + 1 + coronGates (n + 2)) + (n + 1) := by
        rw [coronGates]
        omega
      have hr : coronRand (n + 3) = n + 3 + (n + 1 + 1 + coronRand (n + 2)) +
          (n + 1 + 1 + coronRand (n + 2)) := by
        rw [coronRand]
        omega
      rw [hg, hr]
      exact h

/-- A branch returns `m + 1` valid wires and meets the cost bounds. -/
theorem run_branch (k N base : ℕ) (z : WireId) (m : ℕ) :
    Runs k N base z (m + 1) (2 * (m + 1) + 1 + coronGates (m + 1)) (m + 1 + coronRand (m + 1))
      (m + 2) (branchM base z (m + 1)) :=
  runs_branch (run_cm k N base z (m + 1))

/-- Run the complete program from the empty state. -/
theorem run_body (n k : ℕ) :
    ∃ ds t d, (coronB2ABody n k).run' = ([ds],t) ∧
      Step (BuildState.empty _ _) t (coronGates n + 1) (coronRand n) d ∧
      Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Fin n → BitVec k) (ρ : Fin (coronRand n) → BitVec k),
        (ds.map (valAt t (inputs x ρ))).sum = xorSum (x 0) := by
  let s := BuildState.empty (wordSignature k) (1 * n + coronRand n)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  obtain ⟨ds, t, d, et, ht, hd, ld, vt⟩ :=
    run_cm k _ (randId 1 n 0) _ n u (shareIds n 0) hu.last vu
      (valid_shares u 0 (by decide)) (by simp [shareIds])
      (by simp [hu.rand, randId, s, BuildState.empty])
  refine ⟨ds, t, d, ?_, (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _)
    (Nat.zero_add _), hd, ld, fun x ρ => ?_⟩
  · change coronB2ABody n k s = _
    simp only [coronB2ABody, BuildM.bind_apply, BuildM.pure_apply, eu, et]
  · rw [vt, total]
    exact congrArg (List.foldr (· ^^^ ·) 0) (map_shares u x ρ 0)

end Masking.Coron
