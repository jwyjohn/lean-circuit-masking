/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Simulation

/-!
# PINI for the direct adder

A two-input circuit with `SeparateIndices` becomes PINI after an SNI
refresh of its first operand. The proof includes probes on the unchanged
second operand. All circuits use the word signature.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv Cslib.Circuits

variable {n k t : ℕ}

section First

variable (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)

private abbrev Wires {ι κ : Type} (d : MaskedCircuit (wordSignature k) ι κ n n) :=
  Option (Wire d.inputCount d.size)

private def route : Wires c ⊕ Fin n → Wires (onFirst c)
  | .inl w => w.map (liftWire n)
  | .inr j => some (.input (Fin.natAdd c.inputCount j))

private theorem covers : Function.Surjective (route c) := by
  change ∀ w : Option (Wire (c.inputCount + n) c.size), ∃ v, route c v = w
  rintro (_ | a | j)
  · exact ⟨.inl none, rfl⟩
  · induction a using Fin.addCases with
    | left i => exact ⟨.inl (some (.input i)), rfl⟩
    | right i => exact ⟨.inr i, rfl⟩
  · exact ⟨.inl (some (.gate j)), rfl⟩

private theorem left_value (w : Wires c) (x : Fin 2 → Fin n → BitVec k)
    (r : Fin c.randCount → BitVec k) :
    ((onFirst c).toGadget (wordInterp k)).wire (route c (.inl w)) x r =
      (c.toGadget (wordInterp k)).wire w (fun _ => x 0) r := by
  cases w with
  | none => rfl
  | some w =>
    refine (liftProgram_trace (wordInterp k) c.program ((onFirst c).inputVec x r)
      (m := n) w).trans ?_
    refine congrArg (fun y => c.program.trace (wordInterp k) y w) ?_
    funext i
    simp only [MaskedCircuit.inputVec, onFirst, Fin.addCases_left]
    cases c.src i <;> rfl

private theorem right_value (j : Fin n) (x : Fin 2 → Fin n → BitVec k)
    (r : Fin c.randCount → BitVec k) :
    ((onFirst c).toGadget (wordInterp k)).wire (route c (.inr j)) x r = x 1 j :=
  MaskedCircuit.toGadget_wire_input_share (onFirst c) (wordInterp k) x r
    (Fin.natAdd c.inputCount j) (1,j) (by simp [onFirst])

/-- The extended refresh preserves both secrets. -/
theorem onFirst_implements {e : Encoding n (BitVec k)}
    (hc : Implements (c.toGadget (wordInterp k)) e e fun s => s) :
    Implements ((onFirst c).toGadget (wordInterp k)) e e fun s => s := by
  intro x r i
  fin_cases i
  · exact (congrArg e.decode (funext fun j => left_value c (c.out 0 j) x r)).trans
      (hc (fun _ => x 0) r 0)
  · exact congrArg e.decode (funext fun j => right_value c j x r)

private theorem first_sim (hc : IsSNI (c.toGadget (wordInterp k)) t)
    (P : Finset (Wires (onFirst c))) (X Y : Finset (Fin n)) (hp : P.card + X.card ≤ t) :
    let G := (onFirst c).toGadget (wordInterp k)
    ∃ (D : Finset (Fin n)) (Q : Finset (Wires (onFirst c))), D.card ≤ P.card ∧ P ⊆ Q ∧
      (∀ i j, j ∈ (if i = (0 : Fin 2) then X else Y) → G.out i j ∈ Q) ∧
      Simulatable (G.obs Q) (fun _ => Y ∪ D) := by
  intro G
  obtain ⟨ψ,hψ⟩ := (covers c).hasRightInverse
  let F := c.toGadget (wordInterp k)
  let L := P.image ψ
  have hcL : L.toLeft.card + L.toRight.card ≤ P.card :=
    Finset.card_toLeft_add_card_toRight.trans_le Finset.card_image_le
  have hO : ((Finset.univ : Finset (Fin 1)) ×ˢ X).card = X.card := by simp
  obtain ⟨S,hS,hs⟩ := hc L.toLeft (Finset.univ ×ˢ X) (by omega)
  let U := L.toLeft ∪ F.outWiresAt X
  let V := L.toRight ∪ Y
  refine ⟨S 0 ∪ L.toRight,(U.disjSum V).image (route c),
    (Finset.card_union_le _ _).trans ((Nat.add_le_add_right (hS 0) _).trans hcL), ?_, ?_, ?_⟩
  · intro w hw
    have hmem : L ⊆ U.disjSum V := Finset.subset_disjSum.mpr
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩
    exact Finset.mem_image.mpr ⟨ψ w,hmem (Finset.mem_image_of_mem _ hw),hψ w⟩
  · intro i j hj
    fin_cases i
    · have hout : F.out 0 j ∈ F.outWiresAt X :=
        Finset.mem_image.mpr ⟨(0,j), Finset.mem_product.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
      exact Finset.mem_image.mpr ⟨.inl (F.out 0 j),
        Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ hout),rfl⟩
    · exact Finset.mem_image.mpr ⟨.inr j,
        Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ hj),rfl⟩
  · intro x y hxy
    obtain ⟨e,he⟩ := (hs (fun _ => x 0) (fun _ => y 0) (by
      intro i j hj
      rw [Subsingleton.elim i 0] at hj
      exact hxy 0 j (Finset.mem_union_right _ (Finset.mem_union_left _ hj)))).exists_equiv
    refine sameDist_of_equiv e fun r => funext fun w => ?_
    change G.wire w.val y (e r) = G.wire w.val x r
    obtain ⟨w',hw,hw'⟩ := Finset.mem_image.mp w.property
    rw [← hw']
    cases w' with
    | inl w' =>
      exact (left_value c w' y (e r)).trans ((congrFun (he r)
        ⟨w',Finset.inl_mem_disjSum.mp hw⟩).trans (left_value c w' x r).symm)
    | inr j =>
      have hj : j ∈ Y ∪ (S 0 ∪ L.toRight) := by
        rcases Finset.mem_union.mp (Finset.inr_mem_disjSum.mp hw) with h | h
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_left _ h
      exact (right_value c j y (e r)).trans ((hxy 1 j hj).symm.trans (right_value c j x r).symm)

/-- An SNI refresh absorbs requests on the first input. The remaining
requests fit a common set of at most one extra index per internal probe. -/
theorem onFirst_comp_isPINI {R W : Type} [Fintype R] [DecidableEq W]
    {G : Gadget (Fin 2) (Fin 1) n n (BitVec k) R W}
    (hc : IsSNI (c.toGadget (wordInterp k)) t) (h : SeparateIndices G t) :
    IsPINI (G.comp ((onFirst c).toGadget (wordInterp k))) t := by
  intro P A hp
  have count : P.toLeft.card + P.toRight.card = P.card := Finset.card_toLeft_add_card_toRight
  obtain ⟨X,Y,hX,hY,hs⟩ := h P.toRight A (by omega)
  have hu := Finset.card_union_le A X
  obtain ⟨D,Q,hD,hQ,hm,hd⟩ := first_sim c hc P.toLeft (A ∪ X) (A ∪ Y) (by omega)
  refine ⟨Y ∪ D,(Finset.card_union_le _ _).trans (by omega),?_⟩
  rw [← Finset.union_assoc]
  refine hd.comp_obs hs ?_ hQ Finset.subset_union_left ?_
  · intro i j hj
    apply hm
    split <;> rename_i hi <;> simpa only [hi, ↓reduceIte] using hj
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))

/-- Apply a well-formed unary SNI circuit to the first input. The second
circuit has separate index sets at the same order and a port for every
declared random word. The circuits use independent random tapes. -/
theorem onFirst_seq_isPINI {d : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n}
    (h : c.WellFormed) (hr : ReadsRands d)
    (hc : IsSNI (c.toGadget (wordInterp k)) t)
    (hd : SeparateIndices (d.toGadget (wordInterp k)) t) :
    IsPINI ((seqCircuit d (onFirst c) (onFirst_wellFormed h)).toGadget (wordInterp k)) t :=
  seqCircuit_isPINI_of_comp _ hr (onFirst_comp_isPINI c hc hd)

end First

/-- The extension keeps the input ports of the unary circuit and adds all
share ports of the other operand. -/
theorem onFirst_complete {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n}
    (h : c.Complete) : (onFirst c).Complete := by
  rintro (⟨i,j⟩ | q)
  · fin_cases i
    · obtain ⟨a,ha⟩ := h (.inl (0,j))
      exact ⟨Fin.castAdd n a, by simp [onFirst, ha]⟩
    · exact ⟨Fin.natAdd c.inputCount j, by simp [onFirst]⟩
  · change Fin c.randCount at q
    obtain ⟨a,ha⟩ := h (.inr q)
    exact ⟨Fin.castAdd n a, by simp [onFirst, ha]⟩

/-- Sequential composition preserves the first circuit's input ports and
adds one port for each random word of the second circuit. -/
theorem seqCircuit_complete {σ : Signature.{0}} {ι κ μ : Type*} {a b d : ℕ}
    (c₂ : MaskedCircuit σ κ μ b d) (c₁ : MaskedCircuit σ ι κ a b) (h : c₁.WellFormed)
    (hc : c₁.Complete) : (seqCircuit c₂ c₁ h).Complete := by
  change Function.Surjective (seqSrc c₂ c₁)
  rintro (p | q)
  · obtain ⟨i,hi⟩ := hc (.inl p)
    exact ⟨Fin.castAdd c₂.randCount i, by simp [seqSrc, hi]⟩
  · induction q using Fin.addCases with
    | left q =>
      obtain ⟨i,hi⟩ := hc (.inr q)
      exact ⟨Fin.castAdd c₂.randCount i, by simp [seqSrc, hi]⟩
    | right q => exact ⟨Fin.natAdd c₁.inputCount q, by simp [seqSrc]⟩

/-- Every input share and random word has a port in the composed circuit. -/
theorem refreshedAdd_complete (n k : ℕ) : (refreshedAdd n k).Complete :=
  seqCircuit_complete _ _ _ (onFirst_complete
    (MaskedCircuit.complete_build 1 n n 1 _ (fullRefreshBody n k)))

/-- The composed circuit has valid outputs. -/
theorem refreshedAdd_wellFormed (n k : ℕ) : (refreshedAdd n k).WellFormed :=
  seqCircuit_wellFormed _ _ _ (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (secAdd_buildOk n k))

/-- The composed circuit returns a Boolean sharing of the sum. -/
theorem refreshedAdd_implements (n k : ℕ) :
    Implements ((refreshedAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) :=
  seqCircuit_implements (wordInterp k) (secAdd_implements n k)
    (onFirst_implements _ (fullRefresh_implements n k))

/-- A single refresh suffices for PINI at every order. -/
theorem refreshedAdd_isPINI (n k t : ℕ) :
    IsPINI ((refreshedAdd n k).toGadget (wordInterp k)) t :=
  (onFirst_seq_isPINI (fullRefresh n k) (fullRefresh_wellFormed n k)
    (readsRands_build 2 n n 1 _ (secAddBody n k)) (fullRefresh_isSNI n k)
    (secAdd_separateIndices n k)).each_order t

/-- The direct adder has valid outputs. -/
theorem piniAdd_wellFormed (n k : ℕ) : (piniAdd n k).WellFormed := by
  unfold piniAdd
  split
  · exact MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (xorGadget_buildOk n k)
  split
  · exact MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (addGadget_buildOk n k)
  exact refreshedAdd_wellFormed n k

/-- Every input share and random word has a port in the direct adder. -/
theorem piniAdd_complete (n k : ℕ) : (piniAdd n k).Complete := by
  unfold piniAdd
  split
  · exact MaskedCircuit.complete_build 2 n n 1 0 (xorGadgetBody n k)
  split
  · exact MaskedCircuit.complete_build 2 n n 1 0 (addGadgetBody n k)
  exact refreshedAdd_complete n k

private theorem small_encoding (hn : n ≤ 1) : xorEncoding n k = addEncoding n (BitVec k) := by
  apply congrArg Encoding.mk
  funext a
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [xorSum, List.ofFn_succ]

/-- The direct adder adds two Boolean sharings modulo the word modulus. -/
theorem piniAdd_implements (n k : ℕ) :
    Implements ((piniAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  let Correct := fun c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n =>
    Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1)
  change Correct (piniAdd n k)
  unfold piniAdd
  split
  · rename_i hk
    intro x r i
    exact (xorGadget_implements n k x r i).trans (xor_eq_add_of_le_one hk _ _)
  split
  · rename_i hn
    unfold Correct
    rw [small_encoding hn]
    exact addGadget_implements n k
  exact refreshedAdd_implements n k

/-- The direct adder has PINI for every share count, width and order. -/
theorem piniAdd_isPINI (n k t : ℕ) :
    IsPINI ((piniAdd n k).toGadget (wordInterp k)) t := by
  let Secure := fun c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n =>
    IsPINI (c.toGadget (wordInterp k)) t
  change Secure (piniAdd n k)
  unfold piniAdd
  split
  · exact xorGadget_isPINI n k t
  split
  · exact addGadget_isPINI n k t
  exact refreshedAdd_isPINI n k t

/-- With one more share than probes, the direct adder has probing security. -/
theorem piniAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((piniAdd (n + 1) k).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (piniAdd_isPINI (n + 1) k n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

/-- With at most one share, the ripple circuit has PINI for any width and order. -/
theorem secAddRipple_isPINI_of_small_sharing (n k t : ℕ) (hn : n ≤ 1) :
    IsPINI ((secAddRipple n k).toGadget (wordInterp k)) t := by
  apply IsPINI.each_order
  rw [show n - 1 = 0 by omega]
  exact MixedPINI.isPINI_zero _

end Masking.PINIJoined
