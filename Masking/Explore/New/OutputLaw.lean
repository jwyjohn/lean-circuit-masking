/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# Uniform output sharings from security at order one less than the share count

Fix one output of a correct gadget. Its secret must attain every value.
An experiment can fix the input tuple or draw uniform input sharings.
Its sample size may depend on the experiment.

If every projection that omits one share has the same law across experiments,
every valid sharing has the same probability. The proof only uses that a share
and a secret have the same finite type. It needs no algebra on this type.

For joint uniformity, bundle all ports at each share index. This requires
a common joint law after dropping the same index from every port.
-/

@[expose] public section

namespace Masking

section Experiments

variable {A V : Type*} {n : ℕ} {E : Encoding n V}
  {R : A → Type*} [∀ a, Fintype (R a)] [∀ a, Nonempty (R a)]
  [Fintype V] [DecidableEq V] {s : A → V}

private abbrev others (i : Fin n) : Finset (Fin n) := Finset.univ.erase i

omit [Fintype V] [DecidableEq V] in
private theorem completeAt (i : Fin n) {u v : Fin n → V}
    (h : (others i).restrict v = (others i).restrict u) :
    Function.update u i (v i) = v := by
  funext j
  by_cases hj : j = i
  · simp [hj]
  rw [Function.update_of_ne hj]
  exact (congrFun h ⟨j, by simp [others, hj]⟩).symm

variable (Y : ∀ a, R a → E.Sharing (s a)) (hs : Function.Surjective s)
  (hp : ∀ (i : Fin n) (a b : A),
    SameDist (fun r : R a => (Finset.univ.erase i).restrict (π := fun _ => V) (Y a r).val)
      (fun r : R b => (Finset.univ.erase i).restrict (π := fun _ => V) (Y b r).val))

include hp hs

private theorem count_project (a : A) (u : E.Sharing (s a)) (i : Fin n) :
    count (Y a) u =
      count (fun r => (others i).restrict (Y a r).val) ((others i).restrict u.val) := by
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro r _
  dsimp only
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  -- A projection that occurs once occurs for every secret.
  have onto : Function.Surjective (fun v => E.decode (Function.update u.val i v)) := by
    intro z
    obtain ⟨b, rfl⟩ := hs z
    have eq := hp i a b ((others i).restrict u.val)
    have existsB : ∃ t, (others i).restrict (Y b t).val = (others i).restrict u.val := by
      by_contra! hn
      rw [(count_eq_zero_iff (fun t => (others i).restrict (Y b t).val) _).mpr hn, zero_mul] at eq
      have hz := (Nat.mul_eq_zero.mp eq).resolve_right Fintype.card_pos.ne'
      exact (count_eq_zero_iff _ _).mp hz r h
    obtain ⟨t, ht⟩ := existsB
    exact ⟨(Y b t).val i, (congrArg E.decode (completeAt i ht)).trans (Y b t).property⟩
  -- One coordinate and the secret range over the same finite type.
  have hinj := onto.bijective_of_finite.injective
  have hi : (Y a r).val i = u.val i := by
    apply hinj
    dsimp only
    rw [completeAt i h, Function.update_eq_self, u.property, (Y a r).property]
  apply Subtype.ext
  exact (completeAt i h).symm.trans (by rw [hi, Function.update_eq_self])

private theorem compare_counts (T : Finset (Fin n)) (a b : A)
    (u : E.Sharing (s a)) (v : E.Sharing (s b))
    (h : ∀ i ∉ T, u.val i = v.val i) :
    count (Y a) u * Fintype.card (R b) = count (Y b) v * Fintype.card (R a) := by
  have adjacent (i : Fin n) (c d : A) (x : E.Sharing (s c)) (y : E.Sharing (s d))
      (he : ∀ j, j ≠ i → x.val j = y.val j) :
      count (Y c) x * Fintype.card (R d) = count (Y d) y * Fintype.card (R c) := by
    have hx : (others i).restrict x.val = (others i).restrict y.val :=
      funext fun j => he j.val (Finset.mem_erase.mp j.property).1
    rw [count_project Y hs hp c x i, count_project Y hs hp d y i, hx]
    exact hp i c d _
  induction T using Finset.induction_on generalizing a u with
  | empty =>
    cases n with
    | zero =>
      have single (c : A) (x : E.Sharing (s c)) : count (Y c) x = Fintype.card (R c) :=
        congrArg Finset.card (Finset.filter_eq_self.mpr fun _ _ =>
          Subtype.ext (funext fun i => Fin.elim0 i))
      rw [single, single, Nat.mul_comm]
    | succ n => exact adjacent 0 a b u v fun j _ => h j (by simp)
  | @insert i T _ ih =>
    let w := Function.update u.val i (v.val i)
    obtain ⟨c, hc⟩ := hs (E.decode w)
    let z : E.Sharing (s c) := ⟨w, hc.symm⟩
    have step := adjacent i a c u z fun j hj => (Function.update_of_ne hj _ _).symm
    have rest := ih c z (by
      intro j hj
      by_cases he : j = i
      · simp [z, w, he]
      exact (Function.update_of_ne he _ _).trans (h j (by simp [he, hj])))
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := R c))
    rw [Nat.mul_right_comm, step, Nat.mul_right_comm, rest, Nat.mul_right_comm]

/-- If the secret spans the alphabet and omitting any one share gives a common
law, each experiment is uniform on all valid sharings of its secret. -/
theorem uniformSharing_of_projections (a : A) : IsUniform (Y a) := by
  intro u
  have he (v : E.Sharing (s a)) : count (Y a) v = count (Y a) u :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos
      (compare_counts Y hs hp Finset.univ a a v u (by simp))
  rw [← sum_count (Y a)]
  simp [he, Nat.mul_comm]

end Experiments

section Gadgets

variable {ι κ V W R : Type*} {m n : ℕ} [Fintype V] [DecidableEq V]
  [Fintype R] [Nonempty R] [DecidableEq W]
  {G : Gadget ι κ m n V R W} {E : Encoding m V} {F : Encoding n V}
  {f : (ι → V) → κ → V}

private def outputPositions (o : κ) (T : Finset (Fin n)) : Finset (κ × Fin n) :=
  T.map ⟨fun i => (o,i), fun _ _ h => congrArg Prod.snd h⟩

private def readOutput (G : Gadget ι κ m n V R W) (o : κ) (T : Finset (Fin n))
    (v : G.outWires (outputPositions o T) → V) : T → V :=
  fun i => v ⟨G.out o i.val, Finset.mem_image.mpr
    ⟨(o, i.val), Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩, rfl⟩⟩

/-- A separate map on each output share can change the alphabet. If the
mapped tuple always decodes correctly and spans the new secret alphabet,
its law is uniform for every fixed input. -/
theorem IsSNI.uniform_output_map {U : Type*} [Fintype U] [DecidableEq U]
    (h : IsSNI G (n - 1)) (o : κ) (φ : Fin n → V → U) (D : Encoding n U)
    (s : (ι → Fin m → V) → U)
    (hc : ∀ x r, D.decode (fun i => φ i (G.output x r o i)) = s x)
    (hs : Function.Surjective s) (x : ι → Fin m → V) :
    SameDist (fun r i => φ i (G.output x r o i)) (fun y : D.Sharing (s x) => y.val) := by
  let Y (z : ι → Fin m → V) (r : R) : D.Sharing (s z) :=
    ⟨fun i => φ i (G.output z r o i), hc z r⟩
  have hu : IsUniform (Y x) := by
    refine uniformSharing_of_projections (R := fun _ => R) Y hs ?_ x
    intro i a b
    have sim := h.simulatable_outputs (outputPositions o (others i))
      (by simp [outputPositions, others])
    exact (sim a b (by simp [AgreeOn])).comp
      (fun v (j : others i) => φ j.val (readOutput G o (others i) v j))
  exact (hu.sameDist (isUniform_of_bijective Function.bijective_id)).comp Subtype.val

/-- For a correct gadget with inhabited coins, order `n - 1` SNI gives a uniform
sharing at the selected port for each fixed input. The secret at this port
must attain every value as the actual input tuples vary. -/
theorem IsSNI.uniform_output (h : IsSNI G (n - 1)) (hc : Implements G E F f)
    (o : κ) (hs : Function.Surjective (fun x : ι → Fin m → V =>
      f (fun i => E.decode (x i)) o)) (x : ι → Fin m → V) :
    SameDist (fun r => G.output x r o)
      (fun y : F.Sharing (f (fun i => E.decode (x i)) o) => y.val) :=
  h.uniform_output_map o (fun _ => id) F _ (fun z r => hc z r o) hs x

omit [DecidableEq W] in
/-- A correct gadget with inhabited coins gives independent uniform output
sharings at fixed input if the secret vector is jointly surjective and each
joint projection omitting one common share index has an input-independent law. -/
theorem uniform_outputs_of_projections [Fintype κ] [DecidableEq κ]
    (hc : Implements G E F f)
    (hs : Function.Surjective (fun x : ι → Fin m → V => f (fun i => E.decode (x i))))
    (hp : ∀ (i : Fin n) (x y : ι → Fin m → V),
      SameDist (fun r (j : ↥(Finset.univ.erase i)) o => G.output x r o j.val)
        (fun r (j : ↥(Finset.univ.erase i)) o => G.output y r o j.val))
    (x : ι → Fin m → V) :
    SameDist (G.output x)
      (fun y : (o : κ) → F.Sharing (f (fun i => E.decode (x i)) o) => fun o => (y o).val) := by
  let s := fun z : ι → Fin m → V => f (fun i => E.decode (z i))
  let D : Encoding n (κ → V) := ⟨fun v o => F.decode (fun j => v j o)⟩
  let Y (z : ι → Fin m → V) (r : R) : D.Sharing (s z) :=
    ⟨fun j o => G.output z r o j, funext (hc z r)⟩
  let bundle : ((o : κ) → F.Sharing (s x o)) ≃ D.Sharing (s x) :=
    { toFun := fun y => ⟨fun j o => (y o).val j, funext fun o => (y o).property⟩
      invFun := fun v o => ⟨fun j => v.val j o, congrFun v.property o⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu := uniformSharing_of_projections (R := fun _ => R) Y hs hp x
  exact (hu.sameDist (isUniform_of_bijective bundle.bijective)).comp
    (fun v o j => v.val j o)

omit [DecidableEq W] in
/-- A correct gadget with inhabited coins and a surjective input decoder gives
a uniform output sharing under order `n - 1` probing security. The inputs are
independent uniform sharings. Among the output functions, only the selected
one must be surjective. -/
theorem IsProbingSecure.uniform_output [Fintype ι] [DecidableEq ι]
    (h : IsProbingSecure G E (n - 1)) (hc : Implements G E F f) (he : E.IsSurjective)
    (o : κ) (hs : Function.Surjective (fun s => f s o)) (s : ι → V) :
    SameDist (fun p : ((i : ι) → E.Sharing (s i)) × R =>
      G.output (fun i => (p.1 i).val) p.2 o) (fun y : F.Sharing (f s o) => y.val) := by
  classical
  let S (a : ι → V) := ((i : ι) → E.Sharing (a i)) × R
  have samples (a : ι → V) : Nonempty (S a) := by
    choose z hz using he
    exact ⟨fun i => ⟨z (a i), hz _⟩, Classical.arbitrary R⟩
  let Y (a : ι → V) (p : S a) : F.Sharing (f a o) :=
    ⟨G.output (fun i => (p.1 i).val) p.2 o, by
      rw [hc]
      exact congrArg (fun u => f u o) (funext fun i => (p.1 i).property)⟩
  have hu : IsUniform (Y s) := by
    refine uniformSharing_of_projections (R := S) Y hs ?_ s
    intro i a b
    let O := outputPositions o (others i)
    have hO : (G.outWires O).card ≤ n - 1 :=
      (G.card_outWires_le _).trans (by simp [O, outputPositions, others])
    exact (h _ hO a b).comp (readOutput G o (others i))
  exact (hu.sameDist (isUniform_of_bijective Function.bijective_id)).comp Subtype.val

end Gadgets

end Masking
