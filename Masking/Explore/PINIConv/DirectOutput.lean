/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.SparseA2B
public import Masking.Explore.PINILimits.Relation
public import Masking.Security.MixedPINI.Decoded
public import Masking.LowerBounds.Refresh.Uniformity

/-!
# The output law of a direct conversion

Track all positions except the last. A split can supply this set
from the entire left refresh and the same proper set on the right.
On equal secrets, correctness then fixes the last share. PINI and
input privacy remove the secret from any proper output observation.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Cslib.Circuits Word BCZ Coron CGV Rec PINIModQ

variable {n a b k N base z r : ℕ} {s t : Word.State k N} {xs ys : List WireId}

/-- All positions except the final position. -/
def initial (n : ℕ) := Finset.univ.filter (fun i : Fin n => i.val + 1 < n)

private theorem initial_lt (hn : 0 < n) : (initial n).card < n := by
  let j : Fin n := ⟨n - 1, by omega⟩
  have h : initial n ⊆ Finset.univ.erase j := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨fun e => by rw [e] at this; simp [j] at this; omega,
      Finset.mem_univ _⟩
  have := Finset.card_le_card h
  simp at this
  omega

/-- The first `n - 1` outputs have a joint law independent of all inputs. -/
def InitialFree (c : Circuit n k) : Prop :=
  let G := c.toGadget (wordInterp k)
  Simulatable (G.obs (G.outWiresAt (initial n))) (fun _ => ∅)

/-- Correctness recovers the last output when the decoded inputs agree.
PINI then gives independence for every proper output selection. -/
theorem InitialFree.outputs {c : Circuit n k} (h : InitialFree c) (hc : Child c) (hn : 0 < n) :
    OutputsSimulatable (c.toGadget (wordInterp k)) (n - 1) := by
  let G := c.toGadget (wordInterp k)
  have dec : SimulatableDec (G.obs (G.outWires Finset.univ))
      (addEncoding n (BitVec k)) (fun _ => ∅) := by
    intro x y _ hd
    obtain ⟨e, he⟩ := (h x y (by simp [AgreeOn])).exists_equiv
    refine sameDist_of_equiv e fun ρ => ?_
    have out (l : Fin 1) : G.output y (e ρ) l = G.output x ρ l := by
      refine MixedPINI.xorEncoding_fixesShare n k ⟨n - 1, by omega⟩ _ _
        ((hc.correct y (e ρ) l).trans ((hd l).symm.trans (hc.correct x ρ l).symm)) ?_
      intro i hi
      have m : i ∈ initial n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        omega⟩
      exact congrFun (he ρ) ⟨G.out l i, Finset.mem_image.mpr
        ⟨(l, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, m⟩, rfl⟩⟩
    funext w
    obtain ⟨⟨l, i⟩, _, hw⟩ := Finset.mem_image.mp w.property
    change G.wire w.val y (e ρ) = G.wire w.val x ρ
    rw [← hw]
    exact congrFun (out l) i
  intro O hO
  obtain ⟨A, ca, ha⟩ := hc.secure ∅ (O.image Prod.snd)
    (by simpa using Finset.card_image_le.trans hO)
  have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ca)
  rw [hA, Finset.empty_union, Finset.union_empty] at ha
  have pin : Simulatable (G.obs (G.outWires O)) (fun _ => O.image Prod.snd) :=
    ha.restrict_obs (Finset.image_mono _ (by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩))
  cases n with
  | zero => omega
  | succ d =>
    exact pin.empty_of_dec (dec.restrict_obs (Finset.image_mono _ (Finset.subset_univ _)))
      (addEncoding_isPrivate d _) (addEncoding_isSurjective d _)
      (fun _ => Finset.card_image_le.trans hO)

private theorem call_initial {c : Circuit b k} (h : Trace base c s t xs ys)
    (hc : InitialFree c) (hx : Known base s xs) (lx : xs.length = b)
    (room : base + s.nextRand + c.randCount ≤ N) :
    Transfer base s t c.randCount ∅ (pick ys (initial b)) := by
  refine ⟨⟨_, _, h.step⟩, by rw [h.step.rand, ← Nat.add_assoc]; exact room,
    fun j hj => h.valid j (pick_mem h.len hj), fun u v _ => ?_⟩
  obtain ⟨e, he⟩ := (hc (fun _ => ports b s xs u) (fun _ => ports b s xs v)
    (by simp [AgreeOn])).exists_equiv
  refine ⟨e, fun x y hxu hyv hm j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  change ports b t ys x i = ports b t ys y i
  have ex : ports b s xs x = ports b s xs u := funext (hx.read lx hxu)
  have ey : ports b s xs y = ports b s xs v := funext (hx.read lx hyv)
  rw [h.out, h.out, value, value, ex, ey, hm]
  exact (congrFun (he _) ⟨c.out 0 i, Finset.mem_image.mpr
    ⟨(0, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩).symm

private theorem pad_initial (hn : a + b = n) (ly : ys.length = b)
    (j : WireId) (hj : j ∈ pick (List.replicate a z ++ ys) (initial n)) :
    j ∈ pick ys (initial b) ∨ j = z := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have l : i.val < (List.replicate a z ++ ys).length := by simp [ly, hn]
  rw [← List.getElem_eq_getD (h := l)]
  by_cases h : i.val < a
  · right
    rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
  left
  have := (Finset.mem_filter.mp hi).2
  let u : Fin b := ⟨i.val - a, by omega⟩
  have hu : u ∈ initial b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u]; omega⟩
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h), List.getElem_eq_getD,
    List.length_replicate]
  exact mem_pick hu

private theorem merge_initial {op : Core k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d) (fd : InitialFree d)
    (hn : a + b = n) (hn' : 0 < n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + words k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t g l, op.merge base z n c d xs s = (ds, t) ∧ Step s t g r l ∧
      ds.length = n ∧ Transfer base s t r ∅ (pick ds (initial n)) := by
  unfold words at cost
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  have ld : (xs.drop a).length = b := by rw [List.length_drop]; omega
  obtain ⟨us, u, _, eu, hu, ku, lu, _, su⟩ := run_first hc (show a ≤ n by omega)
    hz vz left (by rw [List.length_take]; omega) (by omega)
  have room : base + u.nextRand + d.randCount ≤ N := by rw [hu.rand]; omega
  obtain ⟨vs, v, ev, hv⟩ := run_call d hd.wf hd.ports (right.keep hu) ld room
  have huv := hu.trans hv.step
  have zv (x) := (huv.old x _ hz).trans (vz x)
  obtain ⟨ds, t, _, et, ht, _, lt, _, st⟩ := sound (show a ≤ n by omega)
    (huv.valid hz) zv (ku.keep hv.step) (hv.known (right.keep hu) ld room)
    lu (by rw [hv.len, hn]) (by rw [huv.rand]; omega)
  refine ⟨ds, t, _, _, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast rfl (by omega) rfl, lt, ?_⟩
  obtain ⟨X, Y, cx, cy, tt⟩ := st ∅ (initial n) (by simp) (by simpa using initial_lt hn')
  obtain ⟨A, ca, _, ta⟩ := su ∅ (initial n) (by simp) (by simpa using initial_lt hn')
  simp only [Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at cx cy ca
  simp only [cx, cy, Finset.union_empty, Finset.empty_union] at tt
  simp only [ca, Finset.empty_union] at ta
  have tb := (call_initial hv fd (right.keep hu) ld room).frame (pick us (initial n)) ku
    (fun _ hj => pick_mem lu hj)
  rw [Finset.empty_union] at tb
  have tc : Transfer base v t _ (pick vs (initial b) ∪ pick us (initial n)) _ :=
    tt.remove (by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      exact (pad_initial hn hv.len j h).imp (Finset.mem_union_left _)
        (fun e => ⟨0, by rw [e]; exact zv⟩))
  exact (((ta.seq tb Finset.Subset.rfl).seq tc Finset.subset_union_right).mono
    Finset.Subset.rfl Finset.subset_union_right).cast (by omega)

private theorem node_initial {op : Core k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d) (fd : InitialFree d)
    (hn : a + b = n) (hn' : 0 < n) (hr : r = c.randCount + d.randCount + words k n) :
    InitialFree (MaskedCircuit.build 1 n n 1 r (op.node n c d)) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, _, _, et, ht, lt, sim⟩ := merge_initial sound hc hd fd hn hn' hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) hr (by rw [ur]; exact le_rfl)
  have e : (op.node (N := 1 * n + r) n c d).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  obtain ⟨raw, Q, h, _, obs⟩ := secure_top _ u t ds e lt hu.size ur vu ht ∅
  simp only [Finset.card_empty, Nat.le_zero, Nat.add_eq_zero_iff, Finset.card_eq_zero] at h
  simp only [h.1, h.2, Finset.empty_union] at obs
  have eq : ((Finset.univ : Finset (Fin 1)) ×ˢ initial n).image Prod.snd = initial n := by
    ext; simp
  intro x y _
  exact obs (Finset.univ ×ˢ initial n) ∅ (by rw [eq]; exact sim)
    x y (by simp) (by simp)

/-- Only the right child needs a law for its initial outputs. -/
theorem Core.initial_step {op : Core k} (sound : op.Sound) (hn : 2 ≤ n)
    (fd : InitialFree (op.circuit (n - n / 2))) : InitialFree (op.circuit n) := by
  rw [Core.circuit, Core.body, dite_eq_left hn]
  exact node_initial sound (Core.spec sound (n / 2)).2.2 (Core.spec sound (n - n / 2)).2.2
    fd (by omega) (by omega) (treeSum_split _ hn)

private theorem leaf_initial {c : Circuit n k} (hn : n ≤ 1) : InitialFree c := by
  have he : initial n = ∅ := by
    ext i
    simp [initial]
    omega
  intro x y _
  apply sameDist_of_equiv (Equiv.refl _)
  intro r
  funext w
  have hw := w.property
  simp [Gadget.outWiresAt, Gadget.outWires, he] at hw

/-- Correctness fixes the second position at equal sums. PINI and input privacy
make both single positions simulatable without input shares. -/
theorem Core.two_sni {op : Core k} (sound : op.Sound) :
    IsSNI ((op.circuit 2).toGadget (wordInterp k)) 1 := by
  have h := (Core.spec sound 2).2.2
  have f : InitialFree (op.circuit 2) :=
    Core.initial_step sound (by decide) (leaf_initial (by decide))
  exact (PINILimits.isSNI_one_iff_isPINI_and_outputsFree _).mpr
    ⟨h.secure, f.outputs h (by decide)⟩

/-- Each split needs only a proper projection of the right child. -/
theorem Core.initial_free {op : Core k} (sound : op.Sound) (n : ℕ) :
    InitialFree (op.circuit n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · exact Core.initial_step sound hn (ih _ (by omega))
    exact leaf_initial (by omega)

/-- Every proper subset of output shares can be simulated without any input. -/
theorem Core.outputs {op : Core k} (sound : op.Sound) (n : ℕ) :
    OutputsSimulatable ((op.circuit n).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · subst n
    exact (isSNI_zero _).outputsSimulatable
  exact (Core.initial_free sound n).outputs (Core.spec sound n).2.2 (by omega)

/-- At every fixed input the tape samples the uniform sharing of the sum. -/
theorem Core.uniform {op : Core k} (sound : op.Sound) (n : ℕ) (x : Fin 1 → Words n k) :
    HasUniformOutput ((op.circuit n).toGadget (wordInterp k)) x 0 (xorEncoding n k)
      ((addEncoding n (BitVec k)).decode (x 0)) := by
  cases n with
  | zero =>
    intro v
    have eq (w : Fin 0 → BitVec k) : w = v := Subsingleton.elim _ _
    simp [count, eq, Nat.mul_comm]
  | succ d =>
    exact (Core.outputs sound _).hasUniformOutput (Core.spec sound _).2.2.correct
      (xorEncoding_isShareBijective _ _) (addEncoding_isSurjective d _) 0
      (fun v => ⟨fun _ => v, rfl⟩) x

/-- First-order SNI for each nontrivial split. -/
theorem Core.one_sni {op : Core k} (sound : op.Sound) (hn : 2 ≤ n) :
    IsSNI ((op.circuit n).toGadget (wordInterp k)) 1 :=
  (PINILimits.isSNI_one_iff_isPINI_and_outputsFree _).mpr
    ⟨(Core.spec sound n).2.2.secure.each_order 1, fun O h => Core.outputs sound n O (by omega)⟩

end Masking.PINIConv.Direct

namespace Masking.PINIConv

/-- The two-share dense tree is 1-SNI at every width. -/
theorem piniRecA2B_two_isSNI (k : ℕ) :
    IsSNI ((piniRecA2B 2 k).toGadget (wordInterp k)) 1 :=
  Direct.Core.two_sni (Direct.dense_sound k)

/-- The two-share sparse tree is 1-SNI at every width. -/
theorem sparseRecA2B_two_isSNI (k : ℕ) :
    IsSNI ((sparseRecA2B 2 k).toGadget (wordInterp k)) 1 :=
  Direct.Core.two_sni (Direct.sparse_sound k)

/-- The dense tree simulates all proper output sets with no input shares. -/
theorem piniRecA2B_outputsSimulatable (n k : ℕ) :
    OutputsSimulatable ((piniRecA2B n k).toGadget (wordInterp k)) (n - 1) :=
  Direct.Core.outputs (Direct.dense_sound k) n

/-- The sparse tree simulates all proper output sets with no input shares. -/
theorem sparseRecA2B_outputsSimulatable (n k : ℕ) :
    OutputsSimulatable ((sparseRecA2B n k).toGadget (wordInterp k)) (n - 1) :=
  Direct.Core.outputs (Direct.sparse_sound k) n

/-- The dense tree samples a uniform Boolean sharing of the sum. -/
theorem piniRecA2B_isUniform_output (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) :
    HasUniformOutput ((piniRecA2B n k).toGadget (wordInterp k)) x 0 (xorEncoding n k)
      ((addEncoding n (BitVec k)).decode (x 0)) :=
  Direct.Core.uniform (Direct.dense_sound k) n x

/-- The sparse tree samples a uniform Boolean sharing of the sum. -/
theorem sparseRecA2B_isUniform_output (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) :
    HasUniformOutput ((sparseRecA2B n k).toGadget (wordInterp k)) x 0 (xorEncoding n k)
      ((addEncoding n (BitVec k)).decode (x 0)) :=
  Direct.Core.uniform (Direct.sparse_sound k) n x

/-- The dense tree is 1-SNI from two shares on. -/
theorem piniRecA2B_isSNI_one (n k : ℕ) (hn : 2 ≤ n) :
    IsSNI ((piniRecA2B n k).toGadget (wordInterp k)) 1 :=
  Direct.Core.one_sni (Direct.dense_sound k) hn

/-- The sparse tree is 1-SNI from two shares on. -/
theorem sparseRecA2B_isSNI_one (n k : ℕ) (hn : 2 ≤ n) :
    IsSNI ((sparseRecA2B n k).toGadget (wordInterp k)) 1 :=
  Direct.Core.one_sni (Direct.sparse_sound k) hn

end Masking.PINIConv
