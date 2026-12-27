/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Mult

/-!
# The algorithms of Coron, Großschädl and Vadnala (CHES 2014): execution of the programs

Each lemma `run_*` runs one part of the program from a given state. It gives the output wires,
the cost and the values. The lemmas for the linear layers also describe each new gate.

* `Masking.CGV.run_carry`: the loop of the secure addition computes the carry of Goubin.
* `Masking.CGV.run_secAdd`: the secure addition adds the secrets.
* `Masking.CGV.run_reshare`: the sharing of one wire.
* `Masking.CGV.run_addAll`: the chain of secure additions.
-/

@[expose] public section

namespace Masking.CGV

open Cslib.Circuits Word BCZ Coron

variable {k N base n : ℕ} {z : WireId}

/-! ### Linear layers -/

/-- The value of a share as the value of a list element. -/
theorem read_get (s : Word.State k N) (xs : List WireId) (x : Words N k) (i : ℕ)
    (hi : i < xs.length) : BCZ.read s xs x i = valAt s x xs[i] := by
  unfold BCZ.read
  rw [← List.getElem_eq_getD (h := hi)]

/-- A longer program does not change the values of old shares. -/
theorem read_keep {s t : Word.State k N} {g r d : ℕ} (h : Step s t g r d) {xs : List WireId}
    (hx : Valid s xs) (hl : xs.length = n) (x : Words N k) (i : Fin n) :
    BCZ.read t xs x i = BCZ.read s xs x i :=
  h.old _ _ (read_valid hx hl i)

/-- The secret of a sharing is the XOR of its shares. -/
theorem total_read (s : Word.State k N) (xs : List WireId) (hl : xs.length = n) (x : Words N k) :
    total s xs x = xorSum (fun i : Fin n => BCZ.read s xs x i) := total_eq s xs hl x

/-- One gate for each share. Gate `i` uses the values of share `i` only. -/
private theorem run_layer {α : Type} (s : Word.State k N) (ps : List α) (hl : ps.length = n)
    (f : α → BuildM (wordSignature k) N WireId) (v : Words N k → α → BitVec k)
    (hf : ∀ a ∈ ps, ∀ (u : Word.State k N) i j, Step s u i 0 j →
      ∃ t, f a u = (N + u.size, t) ∧ Step u t 1 0 0 ∧ ∀ x, valAt t x (N + u.size) = v x a) :
    ∃ zs t, ps.mapM f s = (zs, t) ∧ Step s t n 0 0 ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x i (hi : i < ps.length), BCZ.read t zs x i = v x ps[i]) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∃ i : Fin n, ∀ x y,
        v x (ps[i.val]'(i.isLt.trans_eq hl.symm)) = v y (ps[i.val]'(i.isLt.trans_eq hl.symm)) →
          valAt t x w = valAt t y w := by
  obtain ⟨zs, t, et, ht, hz, lz, vz, wz⟩ := run_mapGates s ps f 1 0 v
    (fun a x y => v x a = v y a) (fun a ha u i j hu => by
      obtain ⟨t, et, ht, vt⟩ := hf a ha u i j hu
      refine ⟨_, t, et, ht, ht.last, vt, fun w hw hw' x y hxy => ?_⟩
      have e : w = N + u.size := by
        rw [ht.size] at hw'
        exact Nat.le_antisymm (Nat.le_of_lt_succ hw') hw
      rw [e, vt, vt]
      exact hxy)
  refine ⟨zs, t, et, ht.cast (by simp [hl]) rfl (by simp), hz, lz.trans hl, fun x i hi => ?_,
    fun w hw hw' => ?_⟩
  · have hi' : i < zs.length := hi.trans_eq lz.symm
    have h := congrArg (fun l => l[i]?) (vz x)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at h
    rw [read_get _ _ _ _ hi']
    exact h
  · obtain ⟨a, ha, h⟩ := wz w hw hw'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, hi.trans_eq hl⟩, h⟩

/-- Run the share-wise XOR. -/
theorem run_xorShares (s : Word.State k N) (xs ys : List WireId) (hx : Valid s xs)
    (hy : Valid s ys) (lx : xs.length = n) (ly : ys.length = n) :
    ∃ zs t, xorSharesM xs ys s = (zs, t) ∧ Step s t n 0 0 ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x (i : Fin n), BCZ.read t zs x i = BCZ.read s xs x i ^^^ BCZ.read s ys x i) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∃ i : Fin n, ∀ x y,
        BCZ.read s xs x i = BCZ.read s xs y i → BCZ.read s ys x i = BCZ.read s ys y i →
          valAt t x w = valAt t y w := by
  have lp : (xs.zip ys).length = n := by simp [lx, ly]
  obtain ⟨zs, t, et, ht, hz, lz, vz, wz⟩ := run_layer s (xs.zip ys) lp
    (fun p => Word.xor p.1 p.2) (fun x p => valAt s x p.1 ^^^ valAt s x p.2) (by
      intro p hp u i j hu
      have h₁ := hx _ (List.of_mem_zip hp).1
      have h₂ := hy _ (List.of_mem_zip hp).2
      obtain ⟨t, et, ht, vt⟩ := run_xor u (hu.valid h₁) (hu.valid h₂)
      exact ⟨t, et, ht, fun x => by rw [vt, hu.old _ _ h₁, hu.old _ _ h₂]⟩)
  have val (x : Words N k) (i : ℕ) (hi : i < (xs.zip ys).length) :
      valAt s x (xs.zip ys)[i].1 ^^^ valAt s x (xs.zip ys)[i].2 =
        BCZ.read s xs x i ^^^ BCZ.read s ys x i := by
    have hi' : i < n := hi.trans_eq lp
    rw [read_get s xs x i (hi'.trans_eq lx.symm), read_get s ys x i (hi'.trans_eq ly.symm),
      List.getElem_zip]
  refine ⟨zs, t, et, ht, hz, lz, fun x i => ?_, fun w hw hw' => ?_⟩
  · exact (vz x i (i.isLt.trans_eq lp.symm)).trans (val x i _)
  · obtain ⟨i, h⟩ := wz w hw hw'
    refine ⟨i, fun x y h₁ h₂ => h x y ?_⟩
    refine (val x i _).trans (Eq.trans ?_ (val y i _).symm)
    rw [h₁, h₂]

/-- The program `f` emits one gate with one input. The gate computes the function `g`, and it is
XOR-affine. -/
def Unary (f : WireId → BuildM (wordSignature k) N WireId) (g : BitVec k → BitVec k) : Prop :=
  ∀ (u : Word.State k N) a, a < N + u.size → ∃ t, f a u = (N + u.size, t) ∧ Step u t 1 0 0 ∧
    ∀ x, valAt t x (N + u.size) = g (valAt u x a)

/-- Run one gate with one input for each share. -/
theorem run_unary {f : WireId → BuildM (wordSignature k) N WireId} {g : BitVec k → BitVec k}
    (hf : Unary f g) (s : Word.State k N) (xs : List WireId) (hx : Valid s xs)
    (lx : xs.length = n) :
    ∃ zs t, xs.mapM f s = (zs, t) ∧ Step s t n 0 0 ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x (i : Fin n), BCZ.read t zs x i = g (BCZ.read s xs x i)) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∃ i : Fin n, ∀ x y,
        BCZ.read s xs x i = BCZ.read s xs y i → valAt t x w = valAt t y w := by
  obtain ⟨zs, t, et, ht, hz, lz, vz, wz⟩ := run_layer s xs lx f (fun x a => g (valAt s x a)) (by
      intro a ha u i j hu
      obtain ⟨t, et, ht, vt⟩ := hf u a (hu.valid (hx a ha))
      exact ⟨t, et, ht, fun x => by rw [vt, hu.old _ _ (hx a ha)]⟩)
  refine ⟨zs, t, et, ht, hz, lz, fun x i => ?_, fun w hw hw' => ?_⟩
  · have hi := i.isLt.trans_eq lx.symm
    rw [vz x i hi, read_get s xs x i hi]
  · obtain ⟨i, h⟩ := wz w hw hw'
    refine ⟨i, fun x y h₁ => h x y ?_⟩
    have hi := i.isLt.trans_eq lx.symm
    rw [read_get s xs x i hi, read_get s xs y i hi] at h₁
    rw [h₁]

/-- A shift to the left is one gate with one input. -/
theorem unary_shl (j : ℕ) :
    Unary (k := k) (N := N) (fun a => Word.shl a j) (fun v => v <<< j) :=
  fun u _ ha => run_shl u ha j

/-- Run the share-wise shift. -/
theorem run_shlShares (s : Word.State k N) (xs : List WireId) (hx : Valid s xs)
    (lx : xs.length = n) :
    ∃ zs t, shlSharesM xs s = (zs, t) ∧ Step s t n 0 0 ∧ Valid t zs ∧ zs.length = n ∧
      (∀ x (i : Fin n), BCZ.read t zs x i = BCZ.read s xs x i <<< 1) ∧
      ∀ w, N + s.size ≤ w → w < N + t.size → ∃ i : Fin n, ∀ x y,
        BCZ.read s xs x i = BCZ.read s xs y i → valAt t x w = valAt t y w :=
  run_unary (unary_shl 1) s xs hx lx

/-- The shift of each share shifts the secret. -/
theorem xorSum_shl (a : Words n k) : xorSum (fun i => a i <<< 1) = xorSum a <<< 1 := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ a, ih fun i => a i.succ, BitVec.shiftLeft_xor_distrib]

/-! ### The totals -/

/-- The secret of the output of the ISW multiplication. -/
theorem total_isw {s t : Word.State k N} {as bs ys : List WireId} (la : as.length = n)
    (lb : bs.length = n) (ly : ys.length = n) {x : Words N k} {M : ℕ → ℕ → BitVec k}
    (h : ∀ i : Fin n, BCZ.read t ys x i = xorSum (entry (pair s as bs x) M i)) :
    total t ys x = total s as x &&& total s bs x := by
  rw [total_read t ys ly, funext h, xorSum_entry, total_read s as la, total_read s bs lb]
  rfl

/-! ### The secure addition -/

/-- The programs of one step of the loop. -/
theorem carry_run {s u v w : Word.State k N} {us as ws ps qs rs : List WireId} {m : ℕ}
    (eu : iswMulM base us as s = (ps, u)) (ev : xorSharesM ps ws u = (qs, v))
    (ew : shlSharesM qs v = (rs, w)) :
    secCarryM base as ws (m + 1) us s = secCarryM base as ws m rs w := by
  rw [secCarryM]
  exact (bind_run eu).trans ((bind_run ev).trans (bind_run ew))

/-- Run the loop. The secret of the output is the carry of Goubin after `i + m` steps. -/
theorem run_carry (m : ℕ) (s : Word.State k N) (us as ws : List WireId) (hu : Valid s us)
    (ha : Valid s as) (hw : Valid s ws) (lu : us.length = n) (la : as.length = n)
    (lw : ws.length = n) (hr : base + s.nextRand + m * (n * (n - 1) / 2) ≤ N) :
    ∃ zs t, secCarryM base as ws m us s = (zs, t) ∧
      Step s t (m * (iswGates n + 2 * n)) (m * (n * (n - 1) / 2)) (m * (n * n)) ∧
      Valid t zs ∧ zs.length = n ∧
      ∀ x (A r : BitVec k) i, total s as x = A ^^^ r → total s ws x = A &&& r →
        total s us x = goubinU A r i → total t zs x = goubinU A r (i + m) := by
  induction m generalizing s us with
  | zero =>
    refine ⟨us, s, rfl, by simpa using Step.refl s, hu, lu, fun x A r i _ _ h => h⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨ps, p, ep, hp, hps, lp, vp, _⟩ := run_isw (base := base) s hu ha lu la (by omega)
    obtain ⟨qs, q, eq, hq, hqs, lq, vq, _⟩ := run_xorShares p ps ws hps (hp.keep hw) lp lw
    obtain ⟨rs, r, er, hr', hrs, lr, vr, _⟩ := run_shlShares q qs hqs lq
    have hs := (hp.trans hq).trans hr'
    obtain ⟨zs, t, et, ht, hz, lz, vt⟩ := ih r rs hrs (hs.keep ha) (hs.keep hw) lr
      (by rw [hs.rand]; omega)
    refine ⟨zs, t, (carry_run ep eq er).trans et,
      (hs.trans ht).cast (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega)
        (by rw [Nat.succ_mul m]; omega), hz, lz, fun x A c i h₁ h₂ h₃ => ?_⟩
    rw [show i + (m + 1) = i + 1 + m by omega]
    refine vt x A c (i + 1) ((total_keep hs ha x).trans h₁) ((total_keep hs hw x).trans h₂) ?_
    have e₁ : total r rs x = total q qs x <<< 1 := by
      rw [total_read r rs lr, funext (vr x), total_read q qs lq]
      exact xorSum_shl _
    have e₂ : total q qs x = total p ps x ^^^ total p ws x := by
      rw [total_read q qs lq, funext (vq x), total_read p ps lp, total_read p ws lw]
      exact xorSum_xor _ _
    rw [e₁, e₂, total_isw lu la lp (vp x), total_keep hp hw, h₁, h₂, h₃]
    rfl

/-- The number of operations of the secure addition that are not XOR-affine. -/
def secAddAnds (n k : ℕ) : ℕ := n * n + (k - 1) * (n * n)

/-- The secure addition from the runs of its parts. -/
theorem secAdd_run {s u v w t : Word.State k N} {xs ys ws as us zs : List WireId}
    (eu : iswMulM base xs ys s = (ws, u)) (ev : xorSharesM xs ys u = (as, v))
    (ew : secCarryM base as ws (k - 1) (List.replicate xs.length z) v = (us, w))
    (et : xorSharesM as us w = (zs, t)) : secAddM base z xs ys s = (zs, t) := by
  rw [secAddM]
  exact (bind_run eu).trans ((bind_run ev).trans ((bind_run ew).trans et))

/-- A list with one valid wire many times is valid. -/
theorem valid_replicate {s : Word.State k N} (hz : z < N + s.size) (m : ℕ) :
    Valid s (List.replicate m z) := by
  intro j hj
  exact (List.eq_of_mem_replicate hj).symm ▸ hz

/-- A sharing with zero shares has the secret zero. -/
theorem total_replicate {s : Word.State k N} (x : Words N k) (hz : valAt s x z = 0) (m : ℕ) :
    total s (List.replicate m z) x = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : total s (List.replicate (m + 1) z) x =
        valAt s x z ^^^ total s (List.replicate m z) x := by
      rw [List.replicate_succ, total, List.map_cons, List.foldr_cons]
      rfl
    rw [h, hz, ih]
    simp

/-- Run the secure addition of two sharings with `n` shares. -/
theorem run_secAdd (s : Word.State k N) (xs ys : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Valid s xs) (hy : Valid s ys) (lx : xs.length = n)
    (ly : ys.length = n) (hr : base + s.nextRand + secAddRand n k ≤ N) :
    ∃ zs t, secAddM base z xs ys s = (zs, t) ∧
      Step s t (secAddGates n k) (secAddRand n k) (secAddAnds n k) ∧
      Valid t zs ∧ zs.length = n ∧ ∀ x, total t zs x = total s xs x + total s ys x := by
  unfold secAddRand at hr
  obtain ⟨ws, p, ep, hp, hws, lw, vw, _⟩ := run_isw (base := base) s hx hy lx ly (by omega)
  obtain ⟨as, q, eq, hq, has, la, va, _⟩ :=
    run_xorShares p xs ys (hp.keep hx) (hp.keep hy) lx ly
  have hpq := hp.trans hq
  obtain ⟨us, r, er, hr', hus, lu, vu⟩ := run_carry (base := base) (k - 1) q
    (List.replicate xs.length z) as ws (valid_replicate (hpq.valid hz) _) has (hq.keep hws)
    (by simpa using lx) la lw (by rw [hpq.rand]; omega)
  obtain ⟨zs, t, et, ht, hzs, lz, vt, _⟩ := run_xorShares r as us (hr'.keep has) hus la lu
  refine ⟨zs, t, secAdd_run ep eq er et, ((hpq.trans hr').trans ht).cast ?_ ?_ ?_, hzs, lz,
    fun x => ?_⟩
  · unfold secAddGates
    omega
  · unfold secAddRand
    omega
  · unfold secAddAnds
    omega
  · have ea : total q as x = total s xs x ^^^ total s ys x := by
      rw [total_read q as la, funext (va x)]
      refine (xorSum_xor _ _).trans ?_
      rw [← total_read p xs lx, ← total_read p ys ly, total_keep hp hx, total_keep hp hy]
    have ew : total q ws x = total s xs x &&& total s ys x := by
      rw [total_keep hq hws, total_isw lx ly lw (vw x)]
    have eu := vu x _ _ 0 ea ew ((total_replicate x ((hpq.old _ _ hz).trans (vz x)) _).trans rfl)
    rw [Nat.zero_add] at eu
    rw [total_read t zs lz, funext (vt x)]
    refine (xorSum_xor _ _).trans ?_
    rw [← total_read r as la, ← total_read r us lu, total_keep hr' has, ea, eu]
    exact (add_eq_xor_goubinU _ _ (k - 1) (by omega)).symm

/-! ### The conversion -/

/-- Run the sharing of one wire. -/
theorem run_reshare (s : Word.State k N) (a : WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (ha : a < N + s.size) (hr : base + s.nextRand + n ≤ N) :
    ∃ ys t, reshareM base z (n + 1) a s = (ys, t) ∧ Step s t (2 * n) n 0 ∧ Valid t ys ∧
      ys.length = n + 1 ∧ (∀ x, total t ys x = valAt s x a) ∧
      LastTrace s t base n (List.replicate n z ++ [a]) ys := by
  have hx : Valid s (List.replicate n z ++ [a]) := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact valid_replicate hz n j h
    · exact (List.mem_singleton.mp h).symm ▸ ha
  obtain ⟨ys, t, et, ht, hy, ly, vy, tr⟩ :=
    run_refreshLast (base := base) s _ hx (by simp) hr
  refine ⟨ys, t, et, ht, hy, ly, fun x => ?_, tr⟩
  rw [vy, total_append, total_replicate x (vz x)]
  simp [total]

/-- One step of the chain. -/
theorem addAll_run {s u v : Word.State k N} {a : WireId} {rest acc ys zs : List WireId}
    (eu : reshareM base z n a s = (ys, u)) (ev : secAddM base z acc ys u = (zs, v)) :
    addAllM base z n (a :: rest) acc s = addAllM base z n rest zs v := by
  rw [addAllM]
  exact (bind_run eu).trans (bind_run ev)

/-- Run the chain of secure additions. -/
theorem run_addAll (s : Word.State k N) (rest acc : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Valid s rest) (hc : Valid s acc) (lc : acc.length = n + 1)
    (hr : base + s.nextRand + rest.length * (n + secAddRand (n + 1) k) ≤ N) :
    ∃ zs t, addAllM base z (n + 1) rest acc s = (zs, t) ∧
      Step s t (rest.length * (2 * n + secAddGates (n + 1) k))
        (rest.length * (n + secAddRand (n + 1) k)) (rest.length * secAddAnds (n + 1) k) ∧
      Valid t zs ∧ zs.length = n + 1 ∧
      ∀ x, total t zs x = total s acc x + (rest.map (valAt s x)).sum := by
  induction rest generalizing s acc with
  | nil => exact ⟨acc, s, rfl, by simpa using Step.refl s, hc, lc, fun x => by simp⟩
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_mul] at hr
    have ha := hx a (by simp)
    have hx' : Valid s rest := fun j hj => hx j (by simp [hj])
    obtain ⟨ys, u, eu, hu, hy, ly, vy, _⟩ :=
      run_reshare (base := base) (n := n) s a hz vz ha (by omega)
    obtain ⟨bs, v, ev, hv, hb, lb, vb⟩ := run_secAdd (base := base) (n := n + 1) u acc ys
      (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x)) (hu.keep hc) hy lc ly
      (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨zs, t, et, ht, hzs, lz, vt⟩ := ih v bs (huv.valid hz)
      (fun x => (huv.old _ _ hz).trans (vz x)) (huv.keep hx') hb lb (by rw [huv.rand]; omega)
    refine ⟨zs, t, (addAll_run eu ev).trans et, (huv.trans ht).cast ?_ ?_ ?_, hzs, lz,
      fun x => ?_⟩
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [vt, vb, total_keep hu hc, vy, huv.map hx', List.map_cons, List.sum_cons]
      exact add_assoc _ _ _

end Masking.CGV
