/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.LowTrace

/-!
# A basis that always admits low traces

Include constants with zero low bits, shifts by zero, doubling, and
shifts that clear the low bits. The number of random words is arbitrary.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv Cslib.Circuits Uses

variable {k m n g : ℕ} {c : A2BCircuit k}

/-- Operations outside the basis with a direct projection on three low bits. -/
def outsideLow : WordOp k → Bool
  | .const x => decide (x.setWidth 3 ≠ 0)
  | .shl j => decide (j = 2)
  | .shr j => decide (0 < j ∧ j < k)
  | o => outsideBinary o

namespace LowTrace

variable {α : Type} (A B : α → BitVec 3) (T : α → Fin m → BitVec 3)

private def agree (f : α → BitVec k) (z : V 3 m) :=
  ∀ s, (f s).setWidth 3 = z (A s) (B s) (T s)

private def next (F : Fin g → V 3 m) (l : ℕ) (z : V 3 m) :=
  available F l z ∨ ∃ o x y, available F l x ∧ available F l y ∧ z = val (o,x,y)

private theorem op_low (hk : 3 ≤ k) (F : Fin g → V 3 m)
    (o : WordOp k) (ho : outsideLow o = false)
    (X : Fin ((wordSignature k).Arity o) → α → BitVec k)
    (hx : ∀ j, ∃ z, available F g z ∧ agree A B T (X j) z) :
    ∃ z, next F g z ∧ agree A B T (fun s => wordInterp k o fun i => X i s) z := by
  have zero : next F g (fun _ _ _ => 0) :=
    .inr ⟨0,a,a,.inl (.inl rfl),.inl (.inl rfl),by funext u v t; exact BitVec.xor_self.symm⟩
  cases o <;> simp only [outsideLow,outsideBinary,Bool.true_eq_false,decide_eq_false_iff_not,
    not_not] at ho
  · exact ⟨_,zero,fun _ => ho⟩
  · rename_i j
    obtain ⟨z,hz,ez⟩ := hx 0
    rcases show j = 0 ∨ j = 1 ∨ 3 ≤ j by omega with rfl | rfl | h
    · refine ⟨z,.inl hz,fun s => ?_⟩
      simpa [wordInterp] using ez s
    · refine ⟨_,.inr ⟨1,z,z,hz,hz,rfl⟩,fun s => ?_⟩
      change (X 0 s <<< 1).setWidth 3 = z (A s) (B s) (T s) + z (A s) (B s) (T s)
      rw [BitVec.setWidth_shiftLeft_of_le hk,ez]
      exact (by decide : ∀ z : BitVec 3, z <<< 1 = z + z) _
    · refine ⟨_,zero,fun s => ?_⟩
      change (X 0 s <<< j).setWidth 3 = 0
      rw [BitVec.setWidth_shiftLeft_of_le hk,BitVec.shiftLeft_eq_zero h]
      rfl
  · rename_i j
    rcases show j = 0 ∨ k ≤ j by omega with rfl | h
    · obtain ⟨z,hz,ez⟩ := hx 0
      refine ⟨z,.inl hz,fun s => ?_⟩
      simpa [wordInterp] using ez s
    · refine ⟨_,zero,fun s => ?_⟩
      change (X 0 s >>> j).setWidth 3 = 0
      rw [BitVec.ushiftRight_eq_zero h,BitVec.setWidth_zero]
      rfl
  all_goals
    obtain ⟨x,hx',ex⟩ := hx 0
    obtain ⟨y,hy,ey⟩ := hx 1
  · refine ⟨_,.inr ⟨0,x,y,hx',hy,rfl⟩,fun s => ?_⟩
    exact (BitVec.setWidth_xor ..).trans (congrArg₂ (· ^^^ ·) (ex s) (ey s))
  · refine ⟨_,.inr ⟨1,x,y,hx',hy,rfl⟩,fun s => ?_⟩
    exact (BitVec.setWidth_add _ _ hk).trans (congrArg₂ (· + ·) (ex s) (ey s))
  · refine ⟨_,.inr ⟨2,x,y,hx',hy,rfl⟩,fun s => ?_⟩
    exact (ThreeBits.run_low hk 4 _ _).trans (congrArg₂ (· - ·) (ex s) (ey s))

private theorem lift_step (F : Fin g → V 3 m) (z : V 3 m) (l : ℕ) (v : V 3 m)
    (h : next F l v) : next (Fin.lastCases z F) l v := by
  have sub : ∀ x, available F l x → available (Fin.lastCases z F) l x := by
    rintro x (e | ⟨i,hi,rfl⟩)
    · exact .inl e
    · exact .inr ⟨i.castSucc,hi,by simp⟩
  rcases h with h | ⟨o,x,y,hx,hy,rfl⟩
  · exact .inl (sub _ h)
  · exact .inr ⟨o,x,y,sub _ hx,sub _ hy,rfl⟩

private theorem project (hk : 3 ≤ k) (p : Program (wordSignature k) n g)
    (hb : countOps p outsideLow = 0) (X : α → Fin n → BitVec k)
    (hx : ∀ i, ∃ z, Raw z ∧ agree A B T (fun s => X s i) z) :
    ∃ F : Fin g → V 3 m, (∀ i, next F i.val (F i)) ∧
      ∀ i, agree A B T (fun s => p.trace (wordInterp k) (X s) (.gate i)) (F i) := by
  induction p with
  | empty => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | @gate g p l ih =>
    rw [countOps_gate] at hb
    obtain ⟨F,hf,ef⟩ := ih (by omega)
    have ho : outsideLow l.op = false := by
      cases h : outsideLow l.op <;> simp [h] at hb ⊢
    let Y := fun j s => p.trace (wordInterp k) (X s) (l.wires j)
    obtain ⟨z,hz,ez⟩ := op_low A B T hk F l.op ho Y (by
      intro j
      unfold Y
      cases l.wires j with
      | input i =>
        obtain ⟨x,hm,he⟩ := hx i
        exact ⟨_,.inl hm,he⟩
      | gate i => exact ⟨_,.inr ⟨i,i.isLt,rfl⟩,ef i⟩)
    refine ⟨Fin.lastCases z F,?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using lift_step F z g z hz
      | cast i => simpa using lift_step F z _ _ (hf i)
    · intro i s
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        exact (congrArg (BitVec.setWidth 3) (Program.eval_gate_last _ _ _ _)).trans (ez s)
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        exact (congrArg (BitVec.setWidth 3)
          (Program.trace_gate_castSucc _ _ _ _ (.gate i))).trans (ef i s)

/-- Each gate in the direct basis supplies its ordinary low three bits. -/
theorem of_basis (hk : 3 ≤ k) (hw : c.WellFormed) (hb : c.countOps outsideLow = 0)
    (e : Fin m ≃ Fin c.randCount) :
    ∃ L : LowTrace c m, ∀ i x t,
      ((c.toGadget (wordInterp k)).wire (some (.gate i)) x t).setWidth 3 =
      L.F i ((x 0 0).setWidth 3) ((x 0 1).setWidth 3) (fun j => (t (e j)).setWidth 3) := by
  let D := (Fin 1 → Fin 2 → BitVec k) × (Fin c.randCount → BitVec k)
  let X (s : D) := c.inputVec s.1 s.2
  let A (s : D) := (s.1 0 0).setWidth 3
  let B (s : D) := (s.1 0 1).setWidth 3
  let ρ (t : Fin c.randCount → BitVec k) (i) := (t (e i)).setWidth 3
  let T (s : D) := ρ s.2
  have hx (i) : ∃ z, Raw z ∧ agree A B T (fun s => X s i) z := by
    unfold X MaskedCircuit.inputVec
    cases c.src i with
    | inl p =>
      obtain ⟨u,j⟩ := p
      fin_cases u
      fin_cases j
      · exact ⟨a,.inl rfl,fun _ => rfl⟩
      · exact ⟨b,.inr (.inl rfl),fun _ => rfl⟩
    | inr j =>
      refine ⟨r (e.symm j),.inr (.inr ⟨_,rfl⟩),fun s => ?_⟩
      simp [r,T,ρ]
  obtain ⟨F,hF,ef⟩ := project A B T hk c.program hb X hx
  have surj : Function.Surjective ρ := by
    intro t
    exact ⟨fun j => (t (e.symm j)).setWidth k,funext fun i => by
      simp [ρ,ThreeBits.lift_low hk]⟩
  refine ⟨⟨ρ,surj,F,fun i => ⟨BitVec.setWidth 3,fun x t => ef i (x,t)⟩,hF,?_⟩,
    fun i x t => ef i (x,t)⟩
  intro j
  obtain ⟨w,ew⟩ := Option.isSome_iff_exists.mp (hw 0 j)
  simp only [Gadget.output_apply,MaskedCircuit.toGadget_out,ew]
  cases w with
  | input i =>
    obtain ⟨z,hz,ez⟩ := hx i
    exact ⟨z,.inl hz,fun x t => ez (x,t)⟩
  | gate i => exact ⟨_,.inr ⟨i,i.isLt,rfl⟩,fun x t => ef i (x,t)⟩

end LowTrace

/-- The direct low basis contains the whole binary basis. -/
theorem outsideLow_of_binary (c : A2BCircuit k) (hb : c.countOps outsideBinary = 0) :
    c.countOps outsideLow = 0 := by
  suffices ∀ {n g} (p : Program (wordSignature k) n g),
      countOps p outsideBinary = 0 → countOps p outsideLow = 0 from this c.program hb
  intro n g p
  induction p with
  | empty => exact fun _ => rfl
  | gate p l ih =>
    rw [countOps_gate,countOps_gate]
    intro h
    have ho : outsideBinary l.op = false := by
      cases e : outsideBinary l.op <;> simp [e] at h ⊢
    have he : outsideLow l.op = false := by
      generalize l.op = o at ho ⊢
      cases o <;> simp [outsideBinary,outsideLow] at ho ⊢
    rw [ih (by omega),he]
    rfl

/-- At width at least three a well-formed correct two-share 1-PINI B2A
in the direct low basis needs at least six gates. -/
theorem six_le_size_of_basis_b2a (hk : 3 ≤ k) (hb : c.countOps outsideLow = 0)
    (h : IsPINIB2A c) : 6 ≤ c.size := by
  obtain ⟨L,_⟩ := LowTrace.of_basis hk h.1 hb (Equiv.refl _)
  exact six_le_size_of_low_b2a hk L h

/-- At width at least three a well-formed correct two-share 1-PINI A2B
in the direct low basis needs at least six gates. -/
theorem six_le_size_of_basis_a2b (hk : 3 ≤ k) (hb : c.countOps outsideLow = 0)
    (h : IsPINIA2B c) : 6 ≤ c.size := by
  obtain ⟨L,_⟩ := LowTrace.of_basis hk h.1 hb (Equiv.refl _)
  exact six_le_size_of_low_a2b hk L h

/-- The original two XOR masks give projected masks. -/
theorem XorMasks.low (hk : 3 ≤ k) (hw : c.WellFormed) (hm : XorMasks c) :
    LowMasks c := by
  obtain ⟨⟨hr,hb⟩,i,j,hij,hi,hj⟩ := hm
  let e := finCongr hr.symm
  obtain ⟨L,hL⟩ := LowTrace.of_basis hk hw (outsideLow_of_binary c hb) e
  have eq (i) (x y : BitVec 3) (t : Fin 1 → BitVec 3) :
      (c.program.trace (wordInterp k) (c.inputVec (fun _ => ![x.setWidth k,y.setWidth k])
        (fun _ => (t 0).setWidth k)) (.gate i)).setWidth 3 = L.F i x y t := by
    have ht : (fun _ : Fin 1 => ((t 0).setWidth k).setWidth 3) = t :=
      funext fun u => (ThreeBits.lift_low hk _).trans (congrArg t (Subsingleton.elim _ _))
    have he := hL i (fun _ => ![x.setWidth k,y.setWidth k]) (fun _ => (t 0).setWidth k)
    change _ = L.F i ((x.setWidth k).setWidth 3) ((y.setWidth k).setWidth 3)
      (fun _ => ((t 0).setWidth k).setWidth 3) at he
    rwa [ThreeBits.lift_low hk,ThreeBits.lift_low hk,ht] at he
  refine ⟨L,i,j,hij,?_,?_⟩
  · funext x y t
    rw [← eq,hi,BitVec.setWidth_xor,ThreeBits.lift_low hk,ThreeBits.lift_low hk]
    rfl
  · funext x y t
    rw [← eq,hj,BitVec.setWidth_xor,ThreeBits.lift_low hk,ThreeBits.lift_low hk]
    rfl

/-- The gate minimum for well-formed correct two-share 1-PINI B2A
with low masks at width at least three. -/
theorem isLeast_size_isPINI_b2a_lowMasks (hk : 3 ≤ k) :
    IsLeast {m : ℕ | ∃ c : A2BCircuit k, LowMasks c ∧ IsPINIB2A c ∧ c.size = m} 7 := by
  obtain ⟨c,hm,hc,he⟩ := (isLeast_size_isPINI_b2a_xorMasks hk).1
  refine ⟨⟨c,hm.low hk hc.1,hc,he⟩,?_⟩
  rintro _ ⟨c,hm,hc,rfl⟩
  exact seven_le_size_of_lowMasks_b2a hk hm hc

end Masking.PINILimits
