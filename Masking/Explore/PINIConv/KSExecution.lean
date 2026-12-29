/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSProgram

/-!
# Execution of the prefix adder

The loop preserves two Boolean sharings. Their XOR sums are the propagate and generate
words of the carry recursion. The final round reads both words and updates
only the generate word.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace KS

variable {k N base n : ℕ} {z o : WireId}

private theorem shift_xor (d : ℕ) (a : Words n k) :
    xorSum (fun i => a i <<< d) = xorSum a <<< d := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ a, ih fun i => a i.succ, BitVec.shiftLeft_xor_distrib]

private theorem run_shift (d : ℕ) (s : Word.State k N) (xs : List WireId)
    (hx : Valid s xs) (lx : xs.length = n) :
    ∃ ys t, shlSharesByM d xs s = (ys, t) ∧ Step s t n 0 0 ∧ Valid t ys ∧
      ys.length = n ∧ ∀ x, total t ys x = total s xs x <<< d := by
  obtain ⟨ys, t, et, ht, hy, ly, vy, _⟩ := run_unary (unary_shl d) s xs hx lx
  refine ⟨ys, t, et, ht, hy, ly, fun x => ?_⟩
  rw [total_read t ys ly, funext (vy x), total_read s xs lx]
  exact shift_xor _ _

private theorem run_xor_total (s : Word.State k N) (xs ys : List WireId)
    (hx : Valid s xs) (hy : Valid s ys) (lx : xs.length = n) (ly : ys.length = n) :
    ∃ zs t, xorSharesM xs ys s = (zs, t) ∧ Step s t n 0 0 ∧ Valid t zs ∧
      zs.length = n ∧ ∀ x, total t zs x = total s xs x ^^^ total s ys x := by
  obtain ⟨zs, t, et, ht, hz, lz, vz, _⟩ := run_xorShares s xs ys hx hy lx ly
  refine ⟨zs, t, et, ht, hz, lz, fun x => ?_⟩
  rw [total_read t zs lz, funext (vz x), total_read s xs lx, total_read s ys ly]
  exact xorSum_xor _ _

private theorem run_gen (d : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hp : Valid s ps) (hg : Valid s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, ksGenM base d ps gs s = (ys, t) ∧
      Step s t (iswGates n + 2 * n) (n * (n - 1) / 2) (n * n) ∧ Valid t ys ∧
      ys.length = n ∧ ∀ x,
        total t ys x = total s gs x ^^^ (total s ps x &&& (total s gs x <<< d)) := by
  obtain ⟨qs, u, eu, hu, hq, lq, vq⟩ := run_shift d s gs hg lg
  obtain ⟨rs, v, ev, hv, hs, ls, vs, _⟩ :=
    run_isw (base := base) u (hu.keep hp) hq lp lq (by rw [hu.rand]; exact hr)
  have huv := hu.trans hv
  obtain ⟨ys, t, et, ht, hy, ly, vy⟩ := run_xor_total v gs rs (huv.keep hg) hs lg ls
  refine ⟨ys, t, ?_, (huv.trans ht).cast (by omega) (by omega) (by omega),
    hy, ly, fun x => ?_⟩
  · unfold ksGenM
    exact (bind_run eu).trans ((bind_run ev).trans et)
  · rw [vy, total_keep huv hg, total_isw lp lq ls (vs x), total_keep hu hp, vq]

private theorem total_ones {s : Word.State k N} {x : Words N k} (hz : valAt s x z = 0)
    (ho : valAt s x o = BitVec.allOnes k) {ps : List WireId} (lp : ps.length = n) :
    total s ps x &&& total s (onesShares z o n) x = total s ps x := by
  cases n with
  | zero => simp [List.eq_nil_of_length_eq_zero lp, total]
  | succ n =>
    have e : total s (onesShares z o (n + 1)) x =
        valAt s x o ^^^ total s (List.replicate n z) x := rfl
    rw [e, ho, total_replicate x hz]
    simp

private theorem run_prop (d : ℕ) (s : Word.State k N) (ps : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Valid s ps) (lp : ps.length = n)
    (hr : base + s.nextRand + 2 * (n * (n - 1) / 2) ≤ N) :
    ∃ ys t, ksPropM base z o d ps s = (ys, t) ∧
      Step s t (n + 2 * iswGates n) (2 * (n * (n - 1) / 2)) (2 * (n * n)) ∧
      Valid t ys ∧ ys.length = n ∧ ∀ x, total t ys x = total s ps x &&& (total s ps x <<< d) := by
  have hw : Valid s (onesShares z o n) := by
    cases n with
    | zero => simp [onesShares, Valid]
    | succ m =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact ho
      · exact valid_replicate hz m j h
  have lw : (onesShares z o n).length = n := by cases n <;> simp [onesShares]
  obtain ⟨qs, u, eu, hu, hq, lq, vq⟩ := run_shift d s ps hp lp
  obtain ⟨rs, v, ev, hv, hs, ls, vs, _⟩ :=
    run_isw (base := base) u hq (hu.keep hw) lq lw (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨ys, t, et, ht, hy, ly, vy, _⟩ :=
    run_isw (base := base) v (huv.keep hp) hs lp ls (by rw [huv.rand]; omega)
  refine ⟨ys, t, ?_, (huv.trans ht).cast (by omega) (by omega) (by omega),
    hy, ly, fun x => ?_⟩
  · unfold ksPropM
    rw [lp]
    exact (bind_run eu).trans ((bind_run ev).trans et)
  · rw [total_isw lp ls ly (vy x), total_keep huv hp, total_isw lq lw ls (vs x),
      total_ones ((hu.old x _ hz).trans (vz x)) ((hu.old x _ ho).trans (vo x)) lq, vq]

private theorem run_loop (m i : ℕ) (s : Word.State k N) (ps gs : List WireId)
    (hz : z < N + s.size) (ho : o < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (vo : ∀ x, valAt s x o = BitVec.allOnes k)
    (hp : Valid s ps) (hg : Valid s gs) (lp : ps.length = n) (lg : gs.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) ≤ N) :
    ∃ as bs t, ksLoopM base z o m (2 ^ i) ps gs s = ((as, bs), t) ∧
      Step s t (m * (3 * iswGates n + 3 * n)) (m * (3 * (n * (n - 1) / 2)))
        (m * (3 * (n * n))) ∧ Valid t as ∧ Valid t bs ∧ as.length = n ∧ bs.length = n ∧
      ∀ x a b, total s ps x = ksP a b i → total s gs x = ksG a b i →
        total t as x = ksP a b (i + m) ∧ total t bs x = ksG a b (i + m) := by
  induction m generalizing i s ps gs with
  | zero =>
    exact ⟨ps, gs, s, rfl, by simpa using Step.refl s, hp, hg, lp, lg,
      fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨qs, u, eu, hu, hq, lq, vq⟩ :=
      run_gen (base := base) (2 ^ i) s ps gs hp hg lp lg (by omega)
    obtain ⟨rs, v, ev, hv, hs, ls, vs⟩ :=
      run_prop (base := base) (2 ^ i) u ps (hu.valid hz) (hu.valid ho)
        (fun x => (hu.old _ _ hz).trans (vz x)) (fun x => (hu.old _ _ ho).trans (vo x))
        (hu.keep hp) lp (by rw [hu.rand]; omega)
    have huv := hu.trans hv
    obtain ⟨as, bs, t, et, ht, ha, hb, la, lb, vt⟩ :=
      ih (i + 1) v rs qs (huv.valid hz) (huv.valid ho)
        (fun x => (huv.old _ _ hz).trans (vz x)) (fun x => (huv.old _ _ ho).trans (vo x))
        hs (hv.keep hq) ls lq (by rw [huv.rand]; omega)
    refine ⟨as, bs, t, ?_, (huv.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega), ha, hb, la, lb,
      fun x a b h₁ h₂ => ?_⟩
    · rw [ksLoopM]
      rw [pow_succ'] at et
      exact (bind_run eu).trans ((bind_run ev).trans et)
    · rw [show i + (m + 1) = i + 1 + m by omega]
      apply vt x a b
      · rw [vs, total_keep hu hp, h₁, ksP]
      · rw [total_keep hv hq, vq, h₁, h₂, ksG]

/-- Execution of the adder with a prescribed number of rounds. The carry window
must cover all positions below the top bit. -/
theorem run_add (R : ℕ) (hR : 1 ≤ R) (hk : k ≤ 2 ^ R + 1)
    (s : Word.State k N) (xs ys : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Valid s xs) (hy : Valid s ys)
    (lx : xs.length = n) (ly : ys.length = n) (hr : base + s.nextRand + ksAddRand n R ≤ N) :
    ∃ zs t, ksAddM base z R xs ys s = (zs, t) ∧
      Step s t (ksAddGates n R) (ksAddRand n R) (ksAddAnds n R) ∧
      Valid t zs ∧ zs.length = n ∧ ∀ x, total t zs x = total s xs x + total s ys x := by
  unfold ksAddRand at hr
  obtain ⟨u, eu, hu, vu⟩ := run_const s (BitVec.allOnes k)
  obtain ⟨ps, p, ep, hp, kp, lp, vp⟩ := run_xor_total u xs ys (hu.keep hx) (hu.keep hy) lx ly
  have hup := hu.trans hp
  obtain ⟨gs, g, eg, hg, kg, lg, vg, _⟩ :=
    run_isw (base := base) p (hup.keep hx) (hup.keep hy) lx ly (by rw [hup.rand]; omega)
  have hpg := hp.trans hg
  have hsg := hu.trans hpg
  obtain ⟨as, bs, l, el, hl, ha, hb, la, lb, vl⟩ :=
    run_loop (base := base) (R - 1) 0 g ps gs (hsg.valid hz) (hpg.valid hu.last)
      (fun x => (hsg.old _ _ hz).trans (vz x)) (fun x => (hpg.old _ _ hu.last).trans (vu x))
      (hg.keep kp) kg lp lg (by rw [hsg.rand]; omega)
  have hsl := hsg.trans hl
  obtain ⟨ds, d, ed, hd, kd, ld, vd⟩ :=
    run_gen (base := base) (2 ^ (R - 1)) l as bs ha hb la lb (by rw [hsl.rand]; omega)
  obtain ⟨cs, c, ec, hc, kc, lc, vc⟩ := run_shift 1 d ds kd ld
  have hpc := ((hg.trans hl).trans hd).trans hc
  obtain ⟨zs, t, et, ht, kz, lz, vt⟩ := run_xor_total c ps cs (hpc.keep kp) kc lp lc
  refine ⟨zs, t, ?_, ((hup.trans hpc).trans ht).cast ?_ ?_ ?_, kz, lz, fun x => ?_⟩
  · unfold ksAddM
    exact (bind_run eu).trans ((bind_run ep).trans ((bind_run eg).trans
      ((bind_run el).trans ((bind_run ed).trans ((bind_run ec).trans et)))))
  · unfold ksAddGates
    omega
  · unfold ksAddRand
    omega
  · unfold ksAddAnds
    omega
  · have e₁ : total p ps x = total s xs x ^^^ total s ys x := by
      rw [vp, total_keep hu hx, total_keep hu hy]
    have e₂ : total g gs x = total s xs x &&& total s ys x := by
      rw [total_isw lx ly lg (vg x), total_keep hup hx, total_keep hup hy]
    obtain ⟨ea, eb⟩ := vl x (total s xs x) (total s ys x) ((total_keep hg kp x).trans e₁) e₂
    rw [Nat.zero_add] at ea eb
    have e₃ : total d ds x = ksG (total s xs x) (total s ys x) R := by
      rw [vd, ea, eb, ← Nat.sub_add_cancel hR, ksG]
      simp
    rw [vt, total_keep hpc kp, e₁, vc, e₃]
    exact (add_eq_xor_ksG _ _ R hk).symm

/-- The top-level adder starts with the zero gate. Its cost includes that gate. -/
theorem run_body (n k R : ℕ) (hR : 1 ≤ R) (hk : k ≤ 2 ^ R + 1) :
    ∃ (u t : Word.State k (2 * n + ksAddRand n R)) (ds : List WireId),
      (ksAddBody n k R).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (ksAddGates n R + 1) (ksAddRand n R) (ksAddAnds n R) ∧
      Valid t ds ∧ ds.length = n ∧
      ∀ x, total t ds x = total u (shareIds n 0) x + total u (shareIds n 1) x := by
  let s := BuildState.empty (wordSignature k) (2 * n + ksAddRand n R)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, et, ht, kd, ld, vt⟩ :=
    run_add (base := randId 2 n 0) (n := n) R hR hk u _ _ hu.last vu
      (valid_shares u 0 (by decide)) (valid_shares u 1 (by decide))
      (by simp [shareIds]) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
  exact ⟨u, t, ds, (bind_run eu).trans (bind_run et),
    (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _) (Nat.zero_add _), kd, ld, vt⟩

end KS

/-- With sufficient rounds the circuit adds the two Boolean secrets. -/
theorem ksAdd_implements (n k R : ℕ) (hR : 1 ≤ R) (hk : k ≤ 2 ^ R + 1) :
    Implements ((ksAdd n k R).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  obtain ⟨u, t, ds, et, _, _, ld, vt⟩ := KS.run_body n k R hR hk
  intro x ρ i
  have h := Word.output_list et ld x ρ i
  refine (congrArg (List.foldr (· ^^^ ·) 0) h).trans ((vt _).trans ?_)
  exact congrArg₂ (· + ·) (total_shares u x ρ 0) (total_shares u x ρ 1)

/-- The prefix adder adds the two Boolean secrets for every share count and width. -/
theorem ksSecAdd_implements (n k : ℕ) :
    Implements ((ksSecAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) :=
  ksAdd_implements n k _ (one_le_ksRounds k) (le_two_pow_ksRounds k)

/-- Gate checks pass, the allocation counter matches the declared count,
and the output lists and wire identifiers validate. -/
theorem ksSecAdd_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (ksAddRand n (ksRounds k)) (ksAddBody n k (ksRounds k)) =
      true := by
  obtain ⟨_, _, _, et, ht, hd, ld, _⟩ :=
    KS.run_body n k _ (one_le_ksRounds k) (le_two_pow_ksRounds k)
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- All output positions select valid program wires. -/
theorem ksSecAdd_wellFormed (n k : ℕ) : (ksSecAdd n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ksSecAdd_buildOk n k)

end Masking.PINIConv
