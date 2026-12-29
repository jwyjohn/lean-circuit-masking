/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Composition
public import Masking.Explore.PINIMixed.Adder
public import Masking.Explore.PINIMixed.Arx
public import Masking.Robust.WireMap

/-!
# A circuit for a typed network

Each step appends the program of one cell. It retains every earlier output for fan-out.
The new circuit has one input for each new random word. The wire map preserves stable
values and reaches each wire when the cell has a port for each random word.
-/

@[expose] public section

namespace Masking.PINIMixed

open Cslib.Circuits

variable {n k a b : ℕ} {ι κ μ : Type}

/-- A conversion from a circuit charges each program gate once. -/
theorem Conv.ofCircuit_gates (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    (Conv.ofCircuit c).gates = c.size := rfl

/-- A conversion from a circuit charges each declared random word once. -/
theorem Conv.ofCircuit_rands (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    (Conv.ofCircuit c).rands = c.randCount := rfl

/-- A typed circuit cell charges each program gate once. -/
theorem MCell.ofCircuit_gates (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
    (d : Fin a → Dom) (e : Fin b → Dom) (F : (Fin a → BitVec k) → Fin b → BitVec k) :
    (MCell.ofCircuit c d e F).gates = c.size := rfl

/-- A typed circuit cell charges each declared random word once. -/
theorem MCell.ofCircuit_rands (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
    (d : Fin a → Dom) (e : Fin b → Dom) (F : (Fin a → BitVec k) → Fin b → BitVec k) :
    (MCell.ofCircuit c d e F).rands = c.randCount := rfl

namespace Flat

variable (p : MaskedCircuit (wordSignature k) ι κ n n)
  (q : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
  (f : Fin a → κ) (hp : p.WellFormed)

/-- Wire of the prefix for each input of the new cell. -/
def feed (hp : p.WellFormed) (i : Fin q.inputCount) :
    Wire (p.inputCount + q.randCount) p.size :=
  match q.src i with
  | .inl (u, j) => ((p.out (f u) j).get (hp _ _)).mapInputs (Fin.castAdd q.randCount)
  | .inr r => .input (Fin.natAdd p.inputCount r)

/-- The old wires in the extended program. -/
def old (w : Wire p.inputCount p.size) :
    Wire (p.inputCount + q.randCount) (p.size + q.size) :=
  (w.mapInputs (Fin.castAdd q.randCount)).castAdd q.size

/-- Append a cell, keeping the previous outputs as well as the new outputs. -/
def push (hp : p.WellFormed) : MaskedCircuit (wordSignature k) ι (κ ⊕ Fin b) n n where
  inputCount := p.inputCount + q.randCount
  randCount := p.randCount + q.randCount
  size := p.size + q.size
  program := (p.program.mapInputs (Fin.castAdd q.randCount)).append (feed p q f hp) q.program
  src := Fin.append (fun i => (p.src i).map id (Fin.castAdd q.randCount))
    (fun r => .inr (Fin.natAdd p.randCount r))
  out := Sum.elim (fun l j => (p.out l j).map (old p q))
    (fun l j => (q.out l j).map (Program.appendedWire (feed p q f hp)))

/-- The outputs of a prefix and a new cell stay valid. -/
theorem push_wellFormed (hq : q.WellFormed) : (push p q f hp).WellFormed := by
  rintro (u | v) j
  · simpa [push] using hp u j
  · simpa [push] using hq v j

/-- The map from two sets of wires to the wires of the combined program. -/
def wires (hp : p.WellFormed) :
    Option (Wire p.inputCount p.size) ⊕ Option (Wire q.inputCount q.size) →
      Option (Wire (p.inputCount + q.randCount) (p.size + q.size)) :=
  Sum.elim (Option.map (old p q)) (Option.map (Program.appendedWire (feed p q f hp)))

private theorem trace_old (x : ι → Fin n → BitVec k)
    (r : Fin (p.randCount + q.randCount) → BitVec k) (w : Wire p.inputCount p.size) :
    (push p q f hp).program.trace (wordInterp k) ((push p q f hp).inputVec x r) (old p q w) =
      p.program.trace (wordInterp k) (p.inputVec x (r ∘ Fin.castAdd q.randCount)) w := by
  have e : (push p q f hp).inputVec x r ∘ Fin.castAdd q.randCount =
      p.inputVec x (r ∘ Fin.castAdd q.randCount) := by
    funext i
    simp only [MaskedCircuit.inputVec, Function.comp_apply, push, Fin.append_left]
    cases p.src i <;> rfl
  refine (Program.trace_append_castAdd (p.program.mapInputs (Fin.castAdd q.randCount))
    (feed p q f hp) (wordInterp k) ((push p q f hp).inputVec x r) q.program
    (w.mapInputs (Fin.castAdd q.randCount))).trans ?_
  cases w with
  | input i => exact congrFun e i
  | gate j =>
    exact congrFun ((Program.eval_mapInputs ..).trans (congrArg (p.program.eval (wordInterp k)) e)) j

private theorem trace_new (x : ι → Fin n → BitVec k)
    (r : Fin (p.randCount + q.randCount) → BitVec k) (w : Wire q.inputCount q.size) :
    (push p q f hp).program.trace (wordInterp k) ((push p q f hp).inputVec x r)
        (Program.appendedWire (feed p q f hp) w) =
      q.program.trace (wordInterp k) (q.inputVec
        (fun i => (p.toGadget (wordInterp k)).output x (r ∘ Fin.castAdd q.randCount) (f i))
        (r ∘ Fin.natAdd p.randCount)) w := by
  refine (Program.trace_append_appendedWire (p.program.mapInputs (Fin.castAdd q.randCount))
    (feed p q f hp) (wordInterp k) ((push p q f hp).inputVec x r) q.program w).trans ?_
  congr 1
  funext i
  unfold feed MaskedCircuit.inputVec
  cases h : q.src i with
  | inl u =>
    let v := (p.out (f u.1) u.2).get (hp _ _)
    have eq := trace_old p q f hp x r v
    unfold old at eq
    have he := Program.trace_append_castAdd (p.program.mapInputs (Fin.castAdd q.randCount))
      (feed p q f hp) (wordInterp k) ((push p q f hp).inputVec x r) q.program
      (v.mapInputs (Fin.castAdd q.randCount))
    refine he.symm.trans (eq.trans ?_)
    change _ = p.wireValue (wordInterp k) x _ (p.out _ _)
    rw [← Option.some_get (hp (f u.1) u.2)]
    rfl
  | inr i => simp [push]

/-- Both random subtuples are independent. All wire values agree. -/
theorem wireMap :
    WireMap ((p.toGadget (wordInterp k)).append (q.toGadget (wordInterp k)) f) (fun w => {w})
      ((push p q f hp).toGadget (wordInterp k)) (fun w => {w}) (wires p q f hp) id
      (Fin.appendEquiv p.randCount q.randCount).symm := by
  constructor
  · rintro (_ | _) x r
    · rename_i w
      cases w with
      | none => rfl
      | some v => exact trace_old p q f hp x r v
    · rename_i w
      cases w with
      | none => rfl
      | some v => exact trace_new p q f hp x r v
  · intro w
    exact (Finset.image_singleton _ _).symm

private theorem onto (hq : q.Complete) : Function.Surjective (wires p q f hp) := by
  rintro (_ | (i | j))
  · exact ⟨.inl none, rfl⟩
  · refine Fin.addCases (fun i => ⟨.inl (some (.input i)), rfl⟩) (fun r => ?_) i
    obtain ⟨u, hu⟩ := hq (.inr r)
    refine ⟨.inr (some (.input u)), ?_⟩
    simp [wires, feed, hu]
  · exact Fin.addCases (fun i => ⟨.inl (some (.gate i)), rfl⟩)
      (fun i => ⟨.inr (some (.gate i)), rfl⟩) j

/-- The circuit produced by one step preserves PINI, including every old output. -/
theorem push_isPINI [Fintype κ] (hq : q.Complete) {t : ℕ}
    (h₁ : IsPINI (p.toGadget (wordInterp k)) t) (h₂ : IsPINI (q.toGadget (wordInterp k)) t) :
    IsPINI ((push p q f hp).toGadget (wordInterp k)) t :=
  isRobustPINI_singleton_iff.mp ((wireMap p q f hp).isRobustPINI
    (Fin.appendEquiv p.randCount q.randCount).symm.bijective (onto p q f hp hq)
    (by rintro (_ | _) j <;> rfl) (isRobustPINI_singleton_iff.mpr (h₁.append h₂ f)))

end Flat

/-- A well-formed circuit cell with a port for every share and random input. -/
def MCell.FromCircuit (C : MCell n k) : Prop :=
  ∃ a b, ∃ q : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n, ∃ d e F,
    C = MCell.ofCircuit q d e F ∧ q.WellFormed ∧ q.Complete

/-- The standard layout gives all the required inputs. -/
theorem MCell.fromCircuit_build {r : ℕ}
    {body : BuildM (wordSignature k) (a * n + r) (List (List WireId))}
    (ok : MaskedCircuit.buildOk a n n b r body = true)
    (d : Fin a → Dom) (e : Fin b → Dom) (F : (Fin a → BitVec k) → Fin b → BitVec k) :
    (MCell.ofCircuit (MaskedCircuit.build a n n b r body) d e F).FromCircuit :=
  ⟨a, b, _, d, e, F, rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    MaskedCircuit.complete_build a n n b r body⟩

namespace Flat

variable [Fintype ι]

private noncomputable def start (ι : Type) [Fintype ι] (n k : ℕ) :
    MaskedCircuit (wordSignature k) ι ι n n where
  inputCount := Fintype.card (ι × Fin n)
  randCount := 0
  size := 0
  program := .empty
  src i := .inl ((Fintype.equivFin _).symm i)
  out i j := some (.input (Fintype.equivFin _ (i, j)))

private theorem start_output (x : ι → Fin n → BitVec k) (r : Fin 0 → BitVec k) :
    ((start ι n k).toGadget (wordInterp k)).output x r = x := by
  funext i j
  exact MaskedCircuit.toGadget_wire_input_share (start ι n k) _ x r
    (Fintype.equivFin _ (i,j)) (i,j) (by simp [start])

private theorem start_isPINI (t : ℕ) :
    IsPINI ((start ι n k).toGadget (wordInterp k)) t := by
  cases n with
  | zero => exact (MixedPINI.isPINI_zero _).each_order t
  | succ n =>
    let idx : Option (Wire (Fintype.card (ι × Fin (n + 1))) 0) → Fin (n + 1)
      | none => 0
      | some (.input i) => ((Fintype.equivFin (ι × Fin (n + 1))).symm i).2
      | some (.gate j) => j.elim0
    refine isPINI_of_index_local _ idx ?_ ?_ t
    · rintro (_ | (i | j)) x y h r
      · rfl
      · exact h ((Fintype.equivFin (ι × Fin (n + 1))).symm i).1
      · exact j.elim0
    · intro i j
      simp [start, idx]

end Flat

namespace MNet

/-- A single program with the declared costs and exactly the selected output shares.
The bijection identifies the product tape. Security transfers at every common cell order. -/
def Realizable [Fintype μ] (N : MNet n k ι κ) (g : μ → κ) : Prop :=
  ∃ c : MaskedCircuit (wordSignature k) ι μ n n,
    c.WellFormed ∧ c.size = N.gates ∧ c.randCount = N.rands ∧
    (∃ e : (Fin c.randCount → BitVec k) ≃ N.toNetwork.Rand,
      ∀ x r, (c.toGadget (wordInterp k)).output x r = (N.gadget g).output x (e r)) ∧
    ∀ t, (∀ C ∈ N.cells, C.IsPINI t) → IsPINI (c.toGadget (wordInterp k)) t

/-- All intermediate sharings of a network of circuit cells can be outputs of one circuit. -/
theorem realizable_all [Fintype ι] [hk : Fintype κ] (N : MNet n k ι κ)
    (h : ∀ C ∈ N.cells, C.FromCircuit) : N.Realizable id := by
  revert hk
  induction N with
  | nil =>
    intro hk
    refine ⟨Flat.start ι n k, fun _ _ => rfl, rfl, rfl, ⟨?_, fun x r => Flat.start_output x r⟩,
      fun t _ => ?_⟩
    · exact Equiv.ofUnique (Fin 0 → BitVec k) PUnit
    · exact Flat.start_isPINI t
  | @snoc κ N C f ih =>
    intro hk
    have hC := h C (by simp)
    obtain ⟨a,b,q,d,e,F,rfl,hq,hq'⟩ := hC
    let : Fintype κ := Fintype.ofInjective (Sum.inl : κ → κ ⊕ Fin b) Sum.inl_injective
    rw [Subsingleton.elim hk (instFintypeSum κ (Fin b))]
    obtain ⟨p,hp,hs,hr,⟨E,ho⟩,hP⟩ := ih (fun D hD => h D (List.mem_append_left _ hD))
    refine ⟨Flat.push p q f hp, Flat.push_wellFormed p q f hp hq,
      congrArg (· + q.size) hs, congrArg (· + q.randCount) hr,
      ⟨(Fin.appendEquiv p.randCount q.randCount).symm.trans (E.prodCongr (Equiv.refl _)), ?_⟩, ?_⟩
    · intro x r
      let z := (Fin.appendEquiv p.randCount q.randCount).symm r
      have he : (p.toGadget (wordInterp k)).output x z.1 =
          N.toNetwork.toGadget.output x (E z.1) := ho x z.1
      have eq : ((Flat.push p q f hp).toGadget (wordInterp k)).output x r =
          ((p.toGadget (wordInterp k)).append (q.toGadget (wordInterp k)) f).output x z := by
        funext u j
        have hw := (Flat.wireMap p q f hp).wire
          (((p.toGadget (wordInterp k)).append (q.toGadget (wordInterp k)) f).out u j) x r
        cases u <;> exact hw
      rw [eq]
      funext u
      cases u with
      | inl i => exact congrFun he i
      | inr l =>
        rw [Gadget.output_append_inr, he]
        rfl
    · intro t ht
      exact Flat.push_isPINI p q f hp hq' (hP t fun D hD => ht D (List.mem_append_left _ hD))
        (ht (MCell.ofCircuit q d e F) (List.mem_append_right _ (by simp)))

/-- Selecting outputs adds no gate and no randomness. -/
theorem realizable [Fintype ι] [Fintype κ] [Fintype μ] (N : MNet n k ι κ)
    (h : ∀ C ∈ N.cells, C.FromCircuit) (g : μ → κ) : N.Realizable g := by
  obtain ⟨p,hp,hs,hr,⟨E,ho⟩,hP⟩ := N.realizable_all h
  let q : MaskedCircuit (wordSignature k) ι μ n n := { p with out := p.out ∘ g }
  have eq : q.toGadget (wordInterp k) = (p.toGadget (wordInterp k)).comapOutputs g := by
    unfold MaskedCircuit.toGadget Gadget.comapOutputs
    congr 1
    funext w x r
    have he : q.inputVec x r = p.inputVec x r := by
      funext i
      simp only [MaskedCircuit.inputVec, q]
      cases p.src i <;> rfl
    cases w with
    | none => rfl
    | some w => exact congrArg (fun v => p.program.trace (wordInterp k) v w) he
  refine ⟨q, fun i => hp (g i), hs, hr, ⟨E, ?_⟩, ?_⟩
  · rw [eq]
    exact fun x r => funext fun i => congrFun (ho x r) (g i)
  · rw [eq]
    exact fun t ht => (hP t ht).comapOutputs g

end MNet

section Instances

variable {r t : ℕ} {B A : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n}
  (wb : B.WellFormed) (cb : B.Complete) (wa : A.WellFormed) (ca : A.Complete)

private theorem convCell (d e : Dom) (w : B.WellFormed) (c : B.Complete) :
    ((Conv.ofCircuit B).cell d e).FromCircuit :=
  ⟨1, 1, B, fun _ => d, fun _ => e, id, rfl, w, c⟩

private theorem addFromCircuit (n k : ℕ) : (addCell n k).FromCircuit :=
  MCell.fromCircuit_build (addGadget_buildOk n k) _ _ _

private theorem xorFromCircuit (n k : ℕ) : (xorCell n k).FromCircuit :=
  MCell.fromCircuit_build (xorGadget_buildOk n k) _ _ _

private theorem swFromCircuit {m : ℕ} (E : Fin n → SExpr k m) (d : Fin m → Dom)
    (e : Dom) (F : (Fin m → BitVec k) → BitVec k) : (swCell E d e F).FromCircuit :=
  MCell.fromCircuit_build (sharewise_buildOk E) _ _ _

include wb cb wa ca

/-- One circuit realizes the adder, with a bijection between its tape and the network tape. -/
theorem convAdder_realizable :
    (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).Realizable adderOut := by
  apply MNet.realizable
  intro C hC
  rw [convAdder_cells] at hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact convCell _ _ wb cb
  · exact convCell _ _ wb cb
  · exact addFromCircuit n k
  · exact convCell _ _ wa ca

/-- One circuit realizes all rounds, including fan-out of the state and the round keys. -/
theorem arxRounds_realizable (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    let S := arxRounds (Conv.ofCircuit B) (Conv.ofCircuit A) a b key m
    S.net.Realizable fun i : Fin 2 => if i = 0 then S.px else S.py := by
  dsimp only
  apply MNet.realizable
  intro C hC
  have h := mem_arxRounds_cells (Conv.ofCircuit B) (Conv.ofCircuit A) a b key hC
  simp only [arxCells, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact swFromCircuit _ _ _ _
  · exact convCell _ _ wb cb
  · exact convCell _ _ wb cb
  · exact addFromCircuit n k
  · exact convCell _ _ wa ca
  · exact xorFromCircuit n k
  · exact swFromCircuit _ _ _ _
  · exact xorFromCircuit n k

variable (hb : (Conv.ofCircuit B).IsB2A) (ha : (Conv.ofCircuit A).IsA2B)
  (pb : IsPINI (B.toGadget (wordInterp k)) t) (pa : IsPINI (A.toGadget (wordInterp k)) t)

include hb ha pb pa

/-- The Boolean adder as one PINI circuit, with exact gate and random word counts. -/
theorem exists_convAdder_circuit :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧ c.size = 2 * B.size + n + A.size ∧
      c.randCount = 2 * B.randCount + A.randCount ∧ IsPINI (c.toGadget (wordInterp k)) t ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) := by
  obtain ⟨c,w,s,u,⟨E,o⟩,p⟩ := convAdder_realizable wb cb wa ca
  refine ⟨c,w,s.trans (convAdder_gates _ _), u.trans (convAdder_rands _ _),
    p t (convAdder_cells_isPINI pb pa), ?_⟩
  intro x ρ i
  rw [o]
  exact convAdder_implements hb ha x (E ρ) i

/-- Any number of rounds as one PINI circuit, with exact gate and random word counts. -/
theorem exists_arxRounds_circuit (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2 ⊕ Fin r) (Fin 2) n n,
      c.WellFormed ∧ c.size = m * (2 * B.size + A.size + 9 * n) ∧
      c.randCount = m * (2 * B.randCount + A.randCount) ∧ IsPINI (c.toGadget (wordInterp k)) t ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  obtain ⟨c,w,s,u,⟨E,o⟩,p⟩ := arxRounds_realizable wb cb wa ca a b key m
  refine ⟨c,w,s.trans (arxRounds_gates _ _ a b key m), u.trans (arxRounds_rands _ _ a b key m),
    p t (fun C hC => arxCells_isPINI pb pa a b C (mem_arxRounds_cells _ _ a b key hC)), ?_⟩
  intro x ρ i
  rw [o]
  exact arxRounds_implements a b key hb ha m x (E ρ) i

end Instances

/-- Transfer two one-word circuit bounds to the adder and the rounds.
Each occurrence of a conversion gets its own tape. -/
theorem conversion_rands_lower {r t : ℕ}
    (oneB : 2 ≤ n → 2 ≤ k → 1 ≤ t →
      ∀ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n,
        (Conv.ofCircuit c).IsB2A → IsPINI (c.toGadget (wordInterp k)) t → 1 ≤ c.randCount)
    (oneA : 2 ≤ n → 2 ≤ k → 1 ≤ t →
      ∀ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n,
        (Conv.ofCircuit c).IsA2B → IsPINI (c.toGadget (wordInterp k)) t → 1 ≤ c.randCount)
    (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (B A : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hb : (Conv.ofCircuit B).IsB2A) (ha : (Conv.ofCircuit A).IsA2B)
    (pb : IsPINI (B.toGadget (wordInterp k)) t) (pa : IsPINI (A.toGadget (wordInterp k)) t)
    (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    3 ≤ (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands ∧
      3*m ≤ (arxRounds (Conv.ofCircuit B) (Conv.ofCircuit A) a b key m).net.rands := by
  have hB := oneB hn hk ht B hb pb
  have hA := oneA hn hk ht A ha pa
  rw [convAdder_rands, arxRounds_rands, Conv.ofCircuit_rands, Conv.ofCircuit_rands]
  have h : 3 ≤ 2 * B.randCount + A.randCount := by omega
  exact ⟨h, (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left m h)⟩

end Masking.PINIMixed
