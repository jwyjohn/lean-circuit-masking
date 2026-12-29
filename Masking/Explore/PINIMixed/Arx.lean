/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Cells

/-!
# Rounds of an add-rotate-XOR design on Boolean-shared words

One round of a generic add-rotate-XOR design on two words `x`, `y` with a round key is

`x' = ((x ⋙ a) + y) ^^^ key`, `y' = (y ⋘ b) ^^^ x'`,

with rotations by the constants `a` and `b` (`arxFn`). The masked round has eight cells: a right
rotation, two Boolean to arithmetic conversions, the share-wise addition, an arithmetic to Boolean
conversion, an XOR with the key, a left rotation, and an XOR. The two conversions are arbitrary
values of `Masking.PINIMixed.Conv`.

The network inputs are `x`, `y` (index `Sum.inl`) and `r` round keys (index `Sum.inr`). Round `i`
uses the key with the index `key i`. The schedule `ℕ → Fin r` requires `1 ≤ r` even for zero
rounds. Several rounds may use the same key.

## Main statements

For each number of rounds `m` and for arbitrary conversions with the hypotheses "is `t`-PINI" and
"implements the conversion":

* `arxRounds_implements`: the masked rounds compute `arxState`, the `m`-fold round function.
* `arxRounds_isPINI`: the masked rounds are `t`-PINI.
* `arxRounds_isProbingSecure`: with `n + 1` shares they are `t`-probing secure for `t ≤ n`.
* `arxRounds_gates` and `arxRounds_rands` give the declared cost of `m` rounds as
  `m * (2 * B.gates + A.gates + 9 * n)` gates and `m * (2 * B.rands + A.rands)` random words.
  The tape cardinality theorem `arxRounds_card_rand` assumes `B.RandOk` and `A.RandOk`.

Instances: `coronCgvArx_*` (each share count, order `n - 1`) and `goubinArx_*` (two shares,
`m * (5 * k + 37)` gates for `1 ≤ k` and `3 * m` random words).

The design is generic. It is not a specification of a named cipher.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

variable {n k r : ℕ}

/-! ### The round function -/

/-- One round on the words: `x' = ((x ⋙ a) + y) ^^^ key` and `y' = (y ⋘ b) ^^^ x'`. -/
def arxFn (a b : ℕ) (key : BitVec k) (p : BitVec k × BitVec k) : BitVec k × BitVec k :=
  (((p.1.rotateRight a) + p.2) ^^^ key, p.2.rotateLeft b ^^^ (((p.1.rotateRight a) + p.2) ^^^ key))

/-- The state after `m` rounds. The secrets of the network inputs are `s`: the words `x` and `y`
and the round keys. Round `i` uses the key with the index `key i`. -/
def arxState (a b : ℕ) (key : ℕ → Fin r) (s : Fin 2 ⊕ Fin r → BitVec k) :
    ℕ → BitVec k × BitVec k
  | 0 => (s (.inl 0), s (.inl 1))
  | m + 1 => arxFn a b (s (.inr (key m))) (arxState a b key s m)

/-! ### One masked round, appended to a network -/

/-- The sharings of a network after one more round: eight new cells with one output each. -/
abbrev RoundIdx (κ : Type) : Type :=
  (((((((κ ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1

/-- An old sharing as a sharing of the network with one more round. -/
abbrev RoundIdx.old {κ : Type} (c : κ) : RoundIdx κ :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl c)))))))

/-- The new word `x'` of a round. -/
abbrev RoundIdx.newX {κ : Type} : RoundIdx κ := .inl (.inl (.inr 0))

/-- The new word `y'` of a round. -/
abbrev RoundIdx.newY {κ : Type} : RoundIdx κ := .inr 0

variable {ι κ : Type}

/-- Append one masked round to the network `N`. The round reads `x` at the sharing `px`, `y` at
`py`, and the key at `pk`. -/
def arxStep (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ) :
    MNet n k ι (RoundIdx κ) :=
  (((((((N.snoc (rotrCell n k a) fun _ => px).snoc
    B.b2aCell fun _ => .inr 0).snoc
    B.b2aCell fun _ => .inl (.inl py)).snoc
    (addCell n k) fun i => if i = 0 then .inl (.inr 0) else .inr 0).snoc
    A.a2bCell fun _ => .inr 0).snoc
    (xorCell n k) fun i => if i = 0 then .inr 0 else .inl (.inl (.inl (.inl (.inl pk))))).snoc
    (rotlCell n k b) fun _ => .inl (.inl (.inl (.inl (.inl (.inl py)))))).snoc
    (xorCell n k) fun i => if i = 0 then .inr 0 else .inl (.inr 0)

/-- The eight cells of one round. -/
def arxCells (B A : Conv n k) (a b : ℕ) : List (MCell n k) :=
  [rotrCell n k a, B.b2aCell, B.b2aCell, addCell n k, A.a2bCell, xorCell n k, rotlCell n k b,
    xorCell n k]

theorem arxStep_cells (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ) :
    (arxStep B A a b N px py pk).cells = N.cells ++ arxCells B A a b := by
  change (((((((N.cells ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_] = _
  simp [arxCells]

/-- Each cell of a round is `t`-PINI if the two conversions are `t`-PINI. -/
theorem arxCells_isPINI {B A : Conv n k} {t : ℕ} (hB : IsPINI B.gadget t)
    (hA : IsPINI A.gadget t) (a b : ℕ) : ∀ C ∈ arxCells B A a b, C.IsPINI t := by
  intro C hC
  simp only [arxCells, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact swCell_isPINI _ _ _ _ t
  · exact hB
  · exact hB
  · exact addCell_isPINI n k t
  · exact hA
  · exact xorCell_isPINI n k t
  · exact swCell_isPINI _ _ _ _ t
  · exact xorCell_isPINI n k t

/-- Each cell of a round is correct if the two conversions are correct. -/
theorem arxCells_correct {B A : Conv n k} (hB : B.IsB2A) (hA : A.IsA2B) (a b : ℕ) :
    ∀ C ∈ arxCells B A a b, C.Correct := by
  intro C hC
  simp only [arxCells, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rotrCell_correct n k a
  · exact hB
  · exact hB
  · exact addCell_correct n k
  · exact hA
  · exact xorCell_correct n k
  · exact rotlCell_correct n k b
  · exact xorCell_correct n k

/-- The declared random count of each cell of a round is correct. -/
theorem arxCells_randOk {B A : Conv n k} (hB : B.RandOk) (hA : A.RandOk) (a b : ℕ) :
    ∀ C ∈ arxCells B A a b, C.RandOk := by
  intro C hC
  simp only [arxCells, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MCell.ofCircuit_randOk ..
  · exact hB
  · exact hB
  · exact MCell.ofCircuit_randOk ..
  · exact hA
  · exact MCell.ofCircuit_randOk ..
  · exact MCell.ofCircuit_randOk ..
  · exact MCell.ofCircuit_randOk ..

/-- The domain of an old sharing does not change. -/
theorem arxStep_dom_old (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ)
    (dι : ι → Dom) (c : κ) :
    (arxStep B A a b N px py pk).dom dι (RoundIdx.old c) = N.dom dι c := rfl

/-- A round is well typed if it reads three Boolean sharings of a well-typed network. -/
theorem arxStep_wellTyped (B A : Conv n k) (a b : ℕ) {N : MNet n k ι κ} {px py pk : κ}
    {dι : ι → Dom} (hN : N.WellTyped dι) (hx : N.dom dι px = .bool) (hy : N.dom dι py = .bool)
    (hk : N.dom dι pk = .bool) : (arxStep B A a b N px py pk).WellTyped dι := by
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hN, fun _ => hx⟩, fun _ => rfl⟩, fun _ => hy⟩, fun i => ?_⟩, fun _ => rfl⟩,
    fun i => ?_⟩, fun _ => hy⟩, fun i => ?_⟩
  · by_cases hi : i = 0 <;> simp [hi, MNet.dom]
  · by_cases hi : i = 0
    · simp [hi, MNet.dom]
    · simpa [hi, MNet.dom] using hk
  · by_cases hi : i = 0 <;> simp [hi, MNet.dom]

/-- The composed function at an old sharing does not change. -/
theorem arxStep_eval_old (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ)
    (s : ι → BitVec k) (c : κ) :
    (arxStep B A a b N px py pk).eval s (RoundIdx.old c) = N.eval s c := rfl

/-- The composed function at the new word `x'`. -/
theorem arxStep_eval_newX (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ)
    (s : ι → BitVec k) :
    (arxStep B A a b N px py pk).eval s RoundIdx.newX =
      (arxFn a b (N.eval s pk) (N.eval s px, N.eval s py)).1 := rfl

/-- The composed function at the new word `y'`. -/
theorem arxStep_eval_newY (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ)
    (s : ι → BitVec k) :
    (arxStep B A a b N px py pk).eval s RoundIdx.newY =
      (arxFn a b (N.eval s pk) (N.eval s px, N.eval s py)).2 := rfl

/-- The gates of one round: two rotations (`3 * n` each), two XOR cells and one addition (`n`
each), and the three conversions. -/
theorem arxStep_gates (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ) :
    (arxStep B A a b N px py pk).gates = N.gates + (2 * B.gates + A.gates + 9 * n) := by
  have h₁ := rotrCell_gates n k a
  have h₂ := rotlCell_gates n k b
  have h₃ := addCell_gates n k
  have h₄ := xorCell_gates n k
  change N.gates + (rotrCell n k a).gates + B.gates + B.gates + (addCell n k).gates + A.gates +
    (xorCell n k).gates + (rotlCell n k b).gates + (xorCell n k).gates = _
  omega

/-- All random words of one round are random words of the three conversions. -/
theorem arxStep_rands (B A : Conv n k) (a b : ℕ) (N : MNet n k ι κ) (px py pk : κ) :
    (arxStep B A a b N px py pk).rands = N.rands + (2 * B.rands + A.rands) := by
  change N.rands + 0 + B.rands + B.rands + 0 + A.rands + 0 + 0 + 0 = _
  omega

/-! ### A sequence of rounds -/

/-- A network for the rounds, with the positions of the current words `x` and `y`. -/
structure ArxNet (n k r : ℕ) where
  /-- The index type of the sharings. -/
  Idx : Type
  [fintypeIdx : Fintype Idx]
  /-- The network. Its inputs are `x`, `y`, and `r` round keys. -/
  net : MNet n k (Fin 2 ⊕ Fin r) Idx
  /-- The sharing of the current word `x`. -/
  px : Idx
  /-- The sharing of the current word `y`. -/
  py : Idx

attribute [instance] ArxNet.fintypeIdx

/-- The round gadget outputs the current words `x` and `y`.
It retains the network input shares and all cell wires. -/
abbrev ArxNet.gadget (S : ArxNet n k r) :
    Gadget (Fin 2 ⊕ Fin r) (Fin 2) n n (BitVec k) S.net.toNetwork.Rand S.net.toNetwork.Wire :=
  S.net.gadget fun i : Fin 2 => if i = 0 then S.px else S.py

/-- The masked rounds. Round `i` uses the key with the index `key i`. -/
def arxRounds (B A : Conv n k) (a b : ℕ) (key : ℕ → Fin r) : ℕ → ArxNet n k r
  | 0 => ⟨Fin 2 ⊕ Fin r, .nil, .inl 0, .inl 1⟩
  | m + 1 =>
    let S := arxRounds B A a b key m
    ⟨RoundIdx S.Idx, arxStep B A a b S.net S.px S.py (S.net.toNetwork.input (.inr (key m))),
      RoundIdx.newX, RoundIdx.newY⟩

section Rounds

variable (B A : Conv n k) (a b : ℕ) (key : ℕ → Fin r)

/-- The cells of `m` rounds: `m` copies of the eight cells of a round. -/
theorem arxRounds_cells (m : ℕ) :
    (arxRounds B A a b key m).net.cells = (List.replicate m (arxCells B A a b)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (arxStep B A a b _ _ _ _).cells = _
    rw [arxStep_cells, ih, List.replicate_succ', List.flatten_append]
    simp

theorem mem_arxRounds_cells {m : ℕ} {C : MCell n k}
    (hC : C ∈ (arxRounds B A a b key m).net.cells) : C ∈ arxCells B A a b := by
  rw [arxRounds_cells, List.mem_flatten] at hC
  obtain ⟨l, hl, hC⟩ := hC
  rwa [List.eq_of_mem_replicate hl] at hC

/-- The typing invariant of the rounds: the network is well typed, and the two current words
are Boolean sharings. -/
theorem arxRounds_typed (m : ℕ) :
    (arxRounds B A a b key m).net.WellTyped (fun _ => .bool) ∧
      (arxRounds B A a b key m).net.dom (fun _ => .bool) (arxRounds B A a b key m).px = .bool ∧
      (arxRounds B A a b key m).net.dom (fun _ => .bool) (arxRounds B A a b key m).py = .bool := by
  induction m with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hN, hx, hy⟩ := ih
    exact ⟨arxStep_wellTyped B A a b hN hx hy (MNet.dom_input _ _ _), rfl, rfl⟩

/-- The composed function of the rounds at the two current words is the state after `m`
rounds. -/
theorem arxRounds_eval (s : Fin 2 ⊕ Fin r → BitVec k) (m : ℕ) :
    ((arxRounds B A a b key m).net.eval s (arxRounds B A a b key m).px,
      (arxRounds B A a b key m).net.eval s (arxRounds B A a b key m).py) =
      arxState a b key s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((arxStep B A a b _ _ _ _).eval s RoundIdx.newX,
      (arxStep B A a b _ _ _ _).eval s RoundIdx.newY) = arxFn a b _ (arxState a b key s m)
    rw [arxStep_eval_newX, arxStep_eval_newY, MNet.eval_input, ih]

/-- The sum of the declared gate counts for `m` rounds. -/
theorem arxRounds_gates (m : ℕ) :
    (arxRounds B A a b key m).net.gates = m * (2 * B.gates + A.gates + 9 * n) := by
  induction m with
  | zero => simp [arxRounds]
  | succ m ih =>
    change (arxStep B A a b _ _ _ _).gates = _
    rw [arxStep_gates, ih]
    ring

/-- **Cost.** `m` rounds use `m * (2 * B.rands + A.rands)` random words. All of them are random
words of the conversions. -/
theorem arxRounds_rands (m : ℕ) :
    (arxRounds B A a b key m).net.rands = m * (2 * B.rands + A.rands) := by
  induction m with
  | zero => simp [arxRounds]
  | succ m ih =>
    change (arxStep B A a b _ _ _ _).rands = _
    rw [arxStep_rands, ih]
    ring

variable {B A}

/-- **Cost.** The tape cardinality of `m` rounds when both conversions satisfy `RandOk`. -/
theorem arxRounds_card_rand (hB : B.RandOk) (hA : A.RandOk) (m : ℕ) :
    Fintype.card (arxRounds B A a b key m).net.toNetwork.Rand =
      (2 ^ k) ^ (m * (2 * B.rands + A.rands)) := by
  rw [← arxRounds_rands]
  exact MNet.card_rand _ fun C hC =>
    arxCells_randOk hB hA a b C (mem_arxRounds_cells B A a b key hC)

/-- **Function.** For each `m`, the masked rounds compute the state after `m` rounds on Boolean
sharings. Output 0 is the word `x` and output 1 is the word `y`. -/
theorem arxRounds_implements (hB : B.IsB2A) (hA : A.IsA2B) (m : ℕ) :
    Implements (arxRounds B A a b key m).gadget (xorEncoding n k) (xorEncoding n k)
      fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2 := by
  obtain ⟨hT, hx, hy⟩ := arxRounds_typed B A a b key m
  have h := (arxRounds B A a b key m).net.implementsWith (fun _ => .bool) hT fun C hC =>
    arxCells_correct hB hA a b C (mem_arxRounds_cells B A a b key hC)
  intro x ρ i
  have he := arxRounds_eval B A a b key (fun j => (xorEncoding n k).decode (x j)) m
  by_cases hi : i = 0
  · subst hi
    have h' := h x ρ (arxRounds B A a b key m).px
    simp only [hx] at h'
    exact h'.trans (congrArg Prod.fst he)
  · have h' := h x ρ (arxRounds B A a b key m).py
    simp only [hy] at h'
    simp only [hi, ite_false]
    refine Eq.trans ?_ (h'.trans (congrArg Prod.snd he))
    change (xorEncoding n k).decode ((arxRounds B A a b key m).net.toNetwork.toGadget.output x ρ
      (if i = 0 then _ else _)) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
    rfl

/-- **Security.** For each `m`, the masked rounds are `t`-PINI if the two conversions are
`t`-PINI. Probes cover the network inputs and all cell wires in every round. -/
theorem arxRounds_isPINI {t : ℕ} (hB : IsPINI B.gadget t) (hA : IsPINI A.gadget t) (m : ℕ) :
    IsPINI (arxRounds B A a b key m).gadget t :=
  MNet.isPINI_gadget _ (fun C hC =>
    arxCells_isPINI hB hA a b C (mem_arxRounds_cells B A a b key hC)) _

end Rounds

/-- **Security.** For each `m`, with `n + 1` shares and `t ≤ n`, the masked rounds are
`t`-probing secure. The inputs `x`, `y`, and the round keys are Boolean sharings. -/
theorem arxRounds_isProbingSecure {n : ℕ} {B A : Conv (n + 1) k} (a b : ℕ) (key : ℕ → Fin r)
    {t : ℕ} (ht : t ≤ n) (hB : IsPINI B.gadget t) (hA : IsPINI A.gadget t) (m : ℕ) :
    IsProbingSecure (arxRounds B A a b key m).gadget (xorEncoding (n + 1) k) t :=
  MNet.isProbingSecure_bool _ ht (fun C hC =>
    arxCells_isPINI hB hA a b C (mem_arxRounds_cells B A a b key hC)) _

/-! ### Each share count: Coron's conversion and the conversion of CGV -/

/-- The rounds with `coronB2A` and `cgvA2B`, for each share count. -/
abbrev coronCgvArx (n k : ℕ) (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) : ArxNet n k r :=
  arxRounds (Conv.coron n k) (Conv.cgv n k) a b key m

theorem coronCgvArx_implements (n k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    Implements (coronCgvArx n k a b key m).gadget (xorEncoding n k) (xorEncoding n k)
      fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2 :=
  arxRounds_implements a b key (Conv.coron_isB2A n k) (Conv.cgv_isA2B n k) m

/-- `m` masked rounds are `(n - 1)`-PINI, for each share count `n` and each `m`. -/
theorem coronCgvArx_isPINI (n k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    IsPINI (coronCgvArx n k a b key m).gadget (n - 1) :=
  arxRounds_isPINI a b key (Conv.coron_isPINI n k _) (Conv.cgv_isPINI n k _) m

/-- `m` masked rounds with `n + 1` shares are `n`-probing secure, for each `m`. -/
theorem coronCgvArx_isProbingSecure (n k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    IsProbingSecure (coronCgvArx (n + 1) k a b key m).gadget (xorEncoding (n + 1) k) n :=
  arxRounds_isProbingSecure a b key le_rfl (Conv.coron_isPINI _ k _) (Conv.cgv_isPINI _ k _) m

theorem coronCgvArx_gates (n k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    (coronCgvArx n k a b key m).net.gates =
      m * (2 * (coronGates n + 1) + (cgvA2BGates n k + 1) + 9 * n) := by
  rw [arxRounds_gates, Conv.coron_gates, Conv.cgv_gates]

theorem coronCgvArx_rands (n k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    (coronCgvArx n k a b key m).net.rands = m * (2 * coronRand n + cgvA2BRand n k) :=
  arxRounds_rands ..

/-! ### Two shares, first order: the conversions with one random word -/

/-- The two-share rounds with the conversions that use one random word. -/
abbrev goubinArx (k : ℕ) (a b : ℕ) (key : ℕ → Fin r) (m : ℕ) : ArxNet 2 k r :=
  arxRounds (Conv.goubinB2A k) (Conv.goubinA2B k) a b key m

theorem goubinArx_implements (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    Implements (goubinArx k a b key m).gadget (xorEncoding 2 k) (xorEncoding 2 k)
      fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2 :=
  arxRounds_implements a b key (Conv.goubinB2A_isB2A k) (Conv.goubinA2B_isA2B k) m

/-- `m` two-share rounds are PINI for each order. The security content is the order one. -/
theorem goubinArx_isPINI (k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    IsPINI (goubinArx k a b key m).gadget t :=
  arxRounds_isPINI a b key (Conv.goubinB2A_isPINI k t) (Conv.goubinA2B_isPINI k t) m

/-- `m` two-share rounds are first-order probing secure, for each `m`. -/
theorem goubinArx_isProbingSecure (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    IsProbingSecure (goubinArx k a b key m).gadget (xorEncoding 2 k) 1 :=
  arxRounds_isProbingSecure a b key le_rfl (Conv.goubinB2A_isPINI k 1)
    (Conv.goubinA2B_isPINI k 1) m

/-- For `1 ≤ k`, the two-share rounds have `m * (5 * k + 37)` gates. Width zero uses `42 * m`. -/
theorem goubinArx_gates (k a b : ℕ) (hk : 1 ≤ k) (key : ℕ → Fin r) (m : ℕ) :
    (goubinArx k a b key m).net.gates = m * (5 * k + 37) := by
  rw [arxRounds_gates, Conv.goubinB2A_gates, Conv.goubinA2B_gates k hk]
  congr 1
  omega

/-- `m` two-share rounds use `3 * m` random words. -/
theorem goubinArx_rands (k a b : ℕ) (key : ℕ → Fin r) (m : ℕ) :
    (goubinArx k a b key m).net.rands = 3 * m := by
  rw [arxRounds_rands, Conv.goubinB2A_rands, Conv.goubinA2B_rands, Nat.mul_comm]

end PINIMixed

end Masking
