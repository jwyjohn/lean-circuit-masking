/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SmallGates
public import Masking.Explore.PINILimits.SeparateArithmetic
public import Masking.Explore.PINILimits.ThirteenRows

/-!
# Operation classes of two-share conversions

Count the arithmetic gates in each builder, including loops with a
width-dependent number of steps. A correct Boolean program at width
at least two must include an operation outside the binary class.
-/

@[expose] public section

namespace Masking.PINIJoined

open Cslib.Circuits PINIConv PINILimits PINIMixed A2BCostAlt

variable {k N : ℕ}

namespace BooleanProgram

variable {α β : Type}

/-- The builder preserves the count of arithmetic gates in every initial state. -/
def Keeps (p : BuildM (wordSignature k) N α) : Prop :=
  ∀ s, countOps (p s).2.program arithmetic = countOps s.program arithmetic

/-- Sequence two count-preserving builders. -/
theorem Keeps.bind {p : BuildM (wordSignature k) N α}
    {f : α → BuildM (wordSignature k) N β} (h : Keeps p) (hf : ∀ x, Keeps (f x)) :
    Keeps (p >>= f) := fun s => (hf (p s).1 (p s).2).trans (h s)

/-- Returning a value preserves the count. -/
theorem ret (a : α) : Keeps (pure a : BuildM (wordSignature k) N α) := fun _ => rfl

/-- Reading a wire preserves the count. -/
theorem get (xs : List WireId) (i : ℕ) : Keeps (getWire (σ := wordSignature k)
    (inputCount := N) xs i) := by
  intro s
  unfold getWire
  split <;> rfl

/-- Reserving a random word preserves the count. -/
theorem rand (b : ℕ) : Keeps (freshRand (σ := wordSignature k) (inputCount := N) b) :=
  fun _ => rfl

/-- Emitting a Boolean operation preserves the count. -/
theorem gate (op : WordOp k) (xs : List WireId) (h : arithmetic op = false) :
    Keeps (emitL (σ := wordSignature k) (inputCount := N) op xs) := by
  intro s
  generalize e : emitL (σ := wordSignature k) op xs s = y
  unfold emitL at e
  split at e
  · unfold emit at e
    split at e
    · subst y
      simp [countOps_gate,h]
    · subst y; rfl
  · subst y
    rfl

/-- Apply a count-preserving builder to a list. -/
theorem map (xs : List α) {f : α → BuildM (wordSignature k) N β}
    (hf : ∀ x, Keeps (f x)) : Keeps (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact ret _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (hf a).bind fun _ => ih.bind fun _ => ret _

/-- Iterate a count-preserving builder. -/
theorem fold (xs : List α) (init : β) {f : β → α → BuildM (wordSignature k) N β}
    (hf : ∀ x y, Keeps (f x y)) : Keeps (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => rw [List.foldlM_nil]; exact ret _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact (hf _ _).bind ih

/-- A builder preserving the count emits a circuit without arithmetic. -/
theorem build {n r : ℕ} {p : BuildM (wordSignature k) (1*n+r) (List (List WireId))}
    (h : Keeps p) : (MaskedCircuit.build 1 n n 1 r p).countOps arithmetic = 0 :=
  h (.empty _ _)

local macro "boolean_steps" : tactic =>
  `(tactic| (dsimp only [Word.xor, Word.shl, Word.and, Word.const] <;>
    repeat' first
      | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
      | with_reducible apply ret
      | with_reducible apply rand
      | with_reducible apply get
      | with_reducible refine map _ (fun _ => ?_)
      | with_reducible refine fold _ _ (fun _ _ => ?_)
      | (with_reducible apply gate) <;> rfl))

private theorem carry (a b w m t : ℕ) :
    Keeps (goubinA2BLoopM (k := k) a b w m t) := by
  induction m generalizing t with
  | zero => rw [goubinA2BLoopM]; exact ret _
  | succ m ih =>
    rw [goubinA2BLoopM]
    boolean_steps
    apply ih

private theorem even (a b w m t : ℕ) :
    Keeps (evenA2BLoopM (k := k) a b w m t) := by
  induction m generalizing t with
  | zero => rw [evenA2BLoopM]; exact ret _
  | succ m ih =>
    rw [evenA2BLoopM]
    boolean_steps
    apply ih

private theorem step (s t u p g j : ℕ) :
    Keeps (ksStep (k := k) (N := N) s t u p g j) := by
  unfold ksStep ksSecShift ksSecAnd ksSecXor
  boolean_steps

private theorem loop (s t u m i : ℕ) (pg : WireId × WireId) :
    Keeps (ksLoop (k := k) (N := N) s t u m i pg) := by
  induction m generalizing i pg with
  | zero => rw [ksLoop]; exact ret _
  | succ m ih =>
    rw [ksLoop]
    exact Keeps.bind (step _ _ _ _ _ _) fun _ => ih _ _

/-- Both carry loops and the prefix program have zero arithmetic gates. -/
theorem specialized (k : ℕ) :
    (goubinA2BOneRand k).countOps arithmetic = 0 ∧
    (evenA2B k).countOps arithmetic = 0 ∧ (ksA2B k).countOps arithmetic = 0 ∧
    (goubinA2B k).countOps arithmetic = 0 := by
  refine ⟨build ?_,build ?_,build ?_,build ?_⟩
  · unfold goubinA2BOneRandBody
    boolean_steps
    apply carry
  · unfold evenA2BBody
    boolean_steps
    apply even
  · unfold ksA2BBody ksInit ksFinal ksSecShift ksSecAnd ksSecXor
    boolean_steps
    apply loop
  · unfold goubinA2BBody
    boolean_steps
    apply carry

/-- The shortened first round also uses Boolean instructions. -/
theorem shortened (k : ℕ) : (shortA2B k).countOps arithmetic = 0 := by
  apply build
  unfold shortA2BBody
  boolean_steps
  apply carry

variable {n : ℕ} (b : ℕ) (xs ys : List WireId)

private theorem pairs (l : List (ℕ × ℕ)) :
    Keeps (iswPairsM (k := k) (inputCount := N) b xs ys l) := by
  induction l with
  | nil => rw [iswPairsM]; exact ret _
  | cons p l ih =>
    cases p
    rw [iswPairsM]
    boolean_steps
    exact ih

private theorem product :
    Keeps (iswMulM (k := k) (inputCount := N) b xs ys) := by
  unfold iswMulM
  boolean_steps
  apply pairs

private theorem gen (d : ℕ) : Keeps (ksGenM (k := k) (inputCount := N) b d xs ys) := by
  unfold ksGenM shlSharesByM xorSharesM
  boolean_steps
  apply product

private theorem prefixLoop (z o m d : ℕ) :
    Keeps (ksLoopM (k := k) (inputCount := N) b z o m d xs ys) := by
  induction m generalizing d xs ys with
  | zero => rw [ksLoopM]; exact ret _
  | succ m ih =>
    rw [ksLoopM]
    unfold ksPropM shlSharesByM
    boolean_steps
    · apply gen
    · apply product
    · apply product
    · apply ih

private theorem prefixAdd (z : ℕ) :
    Keeps (ksSecAddM (k := k) (inputCount := N) b z xs ys) := by
  unfold ksSecAddM ksAddM xorSharesM shlSharesByM
  boolean_steps
  · apply product
  · apply prefixLoop
  · apply gen

private theorem ripple (m : ℕ) (us : List WireId) :
    Keeps (secCarryM (k := k) (inputCount := N) b xs ys m us) := by
  induction m generalizing us with
  | zero => rw [secCarryM]; exact ret _
  | succ m ih =>
    rw [secCarryM]
    unfold xorSharesM shlSharesM
    boolean_steps
    · apply product
    · apply ih

private theorem reshare (z a : ℕ) :
    Keeps (reshareM (k := k) (inputCount := N) b z n a) := by
  unfold reshareM refreshLastM
  split
  · exact ret _
  · boolean_steps

private theorem chains (z : ℕ) :
    Keeps (addAllM (k := k) (inputCount := N) b z n xs ys) ∧
    Keeps (ksAddAllM (k := k) (inputCount := N) b z n xs ys) := by
  induction xs generalizing ys with
  | nil => rw [addAllM,ksAddAllM]; exact ⟨ret _,ret _⟩
  | cons a l ih =>
    rw [addAllM,ksAddAllM]
    constructor
    · unfold secAddM xorSharesM
      boolean_steps
      · apply reshare
      · apply product
      · apply ripple
      · exact (ih _).1
    · exact Keeps.bind (reshare _ _ _) fun _ =>
        Keeps.bind (prefixAdd _ _ _ _) fun _ => (ih _).2

/-- Both chains are Boolean programs for every number of shares. -/
theorem chain_counts (n k : ℕ) :
    (cgvA2B n k).countOps arithmetic = 0 ∧ (ksCgvA2B n k).countOps arithmetic = 0 := by
  refine ⟨build ?_,build ?_⟩
  · unfold cgvA2BBody
    boolean_steps
    cases shareIds n 0 with
    | nil => rw [cgvA2BM]; exact ret _
    | cons a l =>
      rw [cgvA2BM]
      exact Keeps.bind (reshare _ _ _) fun _ => (chains _ _ _ _).1
  · unfold ksCgvA2BBody
    boolean_steps
    cases shareIds n 0 with
    | nil => rw [ksA2BM]; exact ret _
    | cons a l =>
      rw [ksA2BM]
      exact Keeps.bind (reshare _ _ _) fun _ => (chains _ _ _ _).2

private theorem inner (i m : ℕ) :
    Keeps (fullRefreshInnerM (k := k) (inputCount := N) b i m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshInnerM]; exact ret _
  | succ m ih => rw [fullRefreshInnerM]; boolean_steps; apply ih

private theorem outer (m : ℕ) :
    Keeps (fullRefreshOuterM (k := k) (inputCount := N) b m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshOuterM]; exact ret _
  | succ m ih =>
    rw [fullRefreshOuterM]
    exact Keeps.bind (inner _ _ _ _) ih

private theorem full (n k : ℕ) : (fullRefresh n k).countOps arithmetic = 0 :=
  build (Keeps.bind (outer _ _ _) fun _ => ret _)

private theorem append {M g h : ℕ} (q : Program (wordSignature k) N g)
    (f : Fin M → Wire N g) (p : Program (wordSignature k) M h) :
    countOps (appendProgram q f p) arithmetic = countOps q arithmetic + countOps p arithmetic := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rw [appendProgram,countOps_gate,countOps_gate,ih, Nat.add_assoc]
    rfl

private theorem call {c : Rec.Circuit n k} (h : c.countOps arithmetic = 0) :
    Keeps (Rec.call (N := N) b c xs) := by
  intro s
  generalize e : Rec.call b c xs s = y
  unfold Rec.call at e
  split at e
  · subst y
    simp only [append]
    exact Nat.add_eq_left.mpr h
  · subst y; rfl

private theorem refreshedLoop (m i : ℕ) :
    Keeps (RefreshKS.loop (N := N) (fullRefresh n k) b m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [RefreshKS.loop]; apply gen
  | succ m ih =>
    rw [RefreshKS.loop]
    unfold RefreshKS.prop shlSharesByM
    boolean_steps
    · apply gen
    · exact call _ _ (full _ _)
    · apply product
    · apply ih

private theorem balanced (op : Rec.Adder k)
    (ha : ∀ {M : ℕ} n b z xs ys, Keeps (op.add (N := M) n b z xs ys)) (n : ℕ) :
    Keeps (op.a2bBody n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Rec.Adder.a2bBody]
    split
    next hn =>
      unfold Rec.Adder.node Rec.Adder.merge Rec.expand
      boolean_steps
      · exact call _ _ (build (ih _ (by omega)))
      · exact call _ _ (full _ _)
      · exact call _ _ (build (ih _ (by omega)))
      · exact call _ _ (full _ _)
      · apply ha
    next => exact ret _

/-- Both balanced trees with refreshed children have zero arithmetic gates. -/
theorem balanced_counts (n k : ℕ) :
    (recA2B n k).countOps arithmetic = 0 ∧ (xorRecA2B n k).countOps arithmetic = 0 := by
  refine ⟨build (balanced (Rec.prefixAdder k) ?_ n),build (balanced (xorRefreshAdder k) ?_ n)⟩
  · intros; exact prefixAdd _ _ _ _
  · intros
    dsimp only [xorRefreshAdder,RefreshKS.add,xorSharesM,shlSharesByM]
    boolean_steps
    · apply product
    · apply refreshedLoop

private theorem row : Keeps (rowRefreshM (k := k) (N := N) b xs) := by
  intro s
  have h : Keeps ((List.range xs.length).mapM
      (refreshRowM (k := k) (N := N) xs.length (b+s.nextRand) xs)) := by
    unfold refreshRowM
    boolean_steps
  exact h (freshRands b (xs.length * (xs.length-1) / 2) s).2

private theorem compact (m i : ℕ) :
    Keeps (compactLoopM (k := k) (N := N) b m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [compactLoopM]; apply gen
  | succ m ih =>
    rw [compactLoopM]
    unfold compactPropM shlSharesByM
    boolean_steps
    · apply gen
    · apply row
    · apply product
    · apply ih

private theorem direct (op : Direct.Core k)
    (ha : ∀ {M : ℕ} b a xs ys, Keeps (op.run (N := M) b a xs ys)) (n : ℕ) :
    Keeps (op.body n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Direct.Core.body]
    split
    next hn =>
      unfold Direct.Core.node Direct.Core.merge Direct.first
      boolean_steps
      · exact call _ _ (build (ih _ (by omega)))
      · apply row
      · exact call _ _ (build (ih _ (by omega)))
      · apply ha
    next => exact ret _

private theorem lift {g : ℕ} (p : Program (wordSignature k) N g) (m : ℕ) :
    countOps (liftProgram m p) arithmetic = countOps p arithmetic := by
  induction p with
  | empty => rfl
  | gate p l ih => rw [liftProgram,countOps_gate,countOps_gate,ih]; rfl

/-- A final pairwise refresh preserves the absence of arithmetic. -/
theorem post {c : Rec.Circuit n k} (hw : c.WellFormed) (ha : c.countOps arithmetic = 0) :
    (thenRefresh c hw).countOps arithmetic = 0 := by
  unfold thenRefresh seqCircuit MaskedCircuit.countOps
  rw [append,lift]
  exact Nat.add_eq_zero_iff.mpr ⟨ha,full n k⟩

/-- Both direct trees and the strongly refreshed sparse tree use only Boolean gates. -/
theorem direct_counts (n k : ℕ) :
    (piniRecA2B n k).countOps arithmetic = 0 ∧ (sparseRecA2B n k).countOps arithmetic = 0 ∧
    (strongSparseA2B n k).countOps arithmetic = 0 := by
  have h : (sparseRecA2B n k).countOps arithmetic = 0 := by
    apply build (direct (Direct.sparse k) _ n)
    intros
    dsimp only [Direct.sparse,Direct.propagate,xorSharesM,shlSharesM]
    boolean_steps
    · apply product
    · apply compact
  refine ⟨build (direct (Direct.dense k) ?_ n),h,post _ h⟩
  intros
  dsimp only [Direct.dense,PINIModQ.prefixM,xorSharesM,shlSharesM]
  boolean_steps
  · apply product
  · apply compact

end BooleanProgram

private theorem no_shift {g : ℕ} {p : Program (wordSignature k) N g}
    (h : countOps p outsideBinary = 0) : countOps p shift = 0 := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at h ⊢
    refine ⟨ih h.1,?_⟩
    have e := h.2
    generalize l.op = o at e ⊢
    cases o <;> simp [outsideBinary,shift] at *

/-- Class membership and the resulting width bound for a two-share A2B. -/
def RowClass (c : A2BCircuit k) : Prop :=
  ¬ BinaryWord c ∧ SeparateArithmetic c ∧ HasRowBudget c 1 ∧
    2 * Nat.clog 2 k ≤ c.size + 1

/-- A correct program without arithmetic needs a shift at width at least two. -/
theorem rowClass_of_zero (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) fun s => s) (ha : c.countOps arithmetic = 0) : RowClass c := by
  have hs := separateArithmetic_of_zero c ha
  refine ⟨fun h => ?_,hs,hs.rows,two_clog_le_of_separateArithmetic c hs hc⟩
  have hz : c.countOps shift = 0 := no_shift h.2
  have e := width_le_of_rowBudget c hs.rows hc
  rw [hz,ha] at e
  omega

private theorem refresh_rows (c : A2BCircuit k) (ha : c.countOps arithmetic = 0)
    (hw : 0 < c.randCount)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) fun s => s) :
    RowClass (seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k)) := by
  have hs := separateArithmetic_refresh c ha
  refine ⟨fun h => ?_,hs,hs.rows,two_clog_le_of_separateArithmetic _ hs
    (seqCircuit_implements (wordInterp k) hc (addRefreshTwo_implements k))⟩
  have he : 1 + c.randCount = 1 := h.1
  omega

/-- The short carry circuit and its input refresh at the certified widths. -/
theorem shortened_rows (hk : 3 ≤ k) :
    RowClass (shortA2B k) ∧
    RowClass (seqCircuit (shortA2B k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)) :=
  ⟨rowClass_of_zero (by omega) (isSecureA2B_shortA2B hk).2.1 (BooleanProgram.shortened k),
    refresh_rows (shortA2B k) (BooleanProgram.shortened k)
      (by change 0 < 1; decide) (isSecureA2B_shortA2B hk).2.1⟩

/-- Direct wiring and arithmetic refresh cover the small widths. -/
theorem small_rows (k : ℕ) :
    (¬ BinaryWord (a2bWires k) ∧ SeparateArithmetic (a2bWires k) ∧
      HasRowBudget (a2bWires k) 1) ∧
    (BinaryWord (addRefreshTwo k) ∧ SeparateArithmetic (addRefreshTwo k) ∧
      HasRowBudget (addRefreshTwo k) 1) := by
  have h : SeparateArithmetic (a2bWires k) := separateArithmetic_of_zero _ rfl
  have g : SeparateArithmetic (addRefreshTwo k) := by
    intro r
    change Fin 1 → BitVec k at r
    refine ⟨⟨trivial,fun _ => Or.inl fun a _ => ?_⟩,fun _ => Or.inr fun _ b => ?_⟩
    · exact Eq.refl (a + r 0)
    · exact Eq.refl (b - r 0)
  exact ⟨⟨fun e => Nat.zero_ne_one e.1,h,h.rows⟩,⟨⟨rfl,rfl⟩,g,g.rows⟩⟩

/-- The two one-word carry circuits, the logarithmic circuit and the
refreshed shared-product conversion all satisfy the row bound. -/
theorem specialized_rows (hk : 2 ≤ k) :
    (∀ c : A2BCircuit k, TwoA c → RowClass c) ∧
    RowClass (seqCircuit (reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)) ∧
    RowClass (fast k) ∧ RowClass (reuse k) ∧ RowClass (ksA2B k) ∧ RowClass (goubinA2B k) := by
  obtain ⟨a,b,c,d⟩ := BooleanProgram.specialized k
  have hw := (reuse_spec k).2.1
  rw [ite_eq_right (by omega)] at hw
  refine ⟨?_,refresh_rows (reuse k) (reuse_spec k).2.2.2.1 (by omega) (reuse_spec k).1.2.1,
    rowClass_of_zero hk (fast_spec k).1.2.1 (fast_no_arithmetic k),
    rowClass_of_zero hk (reuse_spec k).1.2.1 (reuse_spec k).2.2.2.1,
    rowClass_of_zero hk (ksA2B_implements k) c,
    rowClass_of_zero hk (goubinA2B_implements k) d⟩
  rintro _ (rfl | rfl | rfl)
  · exact rowClass_of_zero hk (goubinA2BOneRand_implements k) a
  · exact rowClass_of_zero hk (evenA2B_implements k) b
  · exact refresh_rows (ksA2B k) c (by change 0 < 3; decide) (ksA2B_implements k)

/-- The short four-bit witness meets the row bound. The thirteen-gate
witness needs two questions and lies outside both restricted classes. -/
theorem short_rows :
    RowClass twentyThree ∧ (¬ BinaryWord thirteen ∧ ¬ SeparateArithmetic thirteen ∧
      ¬ HasRowBudget thirteen 1) := by
  have h : ¬ HasRowBudget thirteen 1 := fun h => absurd
    ((thirteen_budget_iff 1).mp h) (by decide)
  exact ⟨rowClass_of_zero (by decide) twentyThree_isPINIA2B.2.1 (by decide +kernel),
    fun e => absurd e.2 (by decide +kernel),fun e => h e.rows,h⟩

/-- The six general outputs and the ripple chain at two shares satisfy
the row bound for all widths from two. -/
theorem general_rows (hk : 2 ≤ k) :
    RowClass (cgvA2B 2 k) ∧ ∀ c : A2BCircuit k, GeneralOutput c → RowClass c := by
  obtain ⟨a,b⟩ := BooleanProgram.chain_counts 2 k
  obtain ⟨d,e⟩ := BooleanProgram.balanced_counts 2 k
  obtain ⟨f,g,h⟩ := BooleanProgram.direct_counts 2 k
  refine ⟨rowClass_of_zero hk (cgvA2B_implements 2 k) a,?_⟩
  rintro _ ((rfl | rfl | rfl) | rfl | rfl | rfl)
  · exact rowClass_of_zero hk (xorRecA2B_implements 2 k) e
  · exact rowClass_of_zero hk (recA2B_implements 2 k) d
  · exact rowClass_of_zero hk (ksCgvA2B_implements 2 k) b
  · exact rowClass_of_zero hk (piniRecA2B_implements 2 k) f
  · exact rowClass_of_zero hk (sparseRecA2B_implements 2 k) g
  · exact rowClass_of_zero hk (strongSparseA2B_implements 2 k) h

/-- The two interval conversions always use at least two words. -/
theorem pair_outside_binary (k : ℕ) :
    ¬ BinaryWord (pairRecA2B 2 k) ∧ ¬ BinaryWord (strongPairA2B 2 k) := by
  have p := (pairRecA2B_cost 2 k).2
  have q := (strongPairA2B_cost 2 k).2
  rw [show Direct.pairCount 2 = 1 by decide,mul_one] at p q
  have := one_le_ksRounds k
  constructor <;> intro h <;> have := h.1 <;> omega

/-- A single arithmetic count suffices for both interval variants.
The output refresh adds only Boolean gates. -/
theorem pair_rows_of_zero (hk : 2 ≤ k) (h : (pairRecA2B 2 k).countOps arithmetic = 0) :
    RowClass (pairRecA2B 2 k) ∧ RowClass (strongPairA2B 2 k) :=
  ⟨rowClass_of_zero hk (pairRecA2B_implements 2 k) h,
    rowClass_of_zero hk (strongPairA2B_implements 2 k) (BooleanProgram.post _ h)⟩

end Masking.PINIJoined
