/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Rigidity
public import Masking.Complexity.Measures

/-!
# No refresh of four or more shares with the minimal randomness on bits

This file proves that a circuit on bits cannot be a correct `(n - 1)`-SNI refresh of `n ≥ 4` shares
with `n - 1` random bits. Each gate can compute an arbitrary function of at most `n - 2` wires.
Thus the result includes each circuit with gates that have two inputs, for example AND and XOR.
For 4 shares, 3 random bits are not sufficient. For 5 shares, 4 random bits are not sufficient.

The condition on the number of inputs is a condition on each operation of the signature, not only on the
operations that the circuit uses.

The result extends to words of `k ≥ 1` bits for each circuit over `wordSignature k` without a right
shift by one or more positions (`.shr s` with `s > 0`). The reason is that the lowest bit of each other
operation of `wordSignature k` is a function of the lowest bits of the arguments. Thus the lowest bits
are a circuit on bits. For `k = 1` the right shifts are also permitted.

## Main statements

* `Masking.not_isSNI_of_arity_le`: the result for an arbitrary gate basis on bits.
* `Masking.bool_refresh_not_isSNI`: the result for the basis `boolSignature`.
* `Masking.word_one_refresh_not_isSNI`: the result for the basis `wordSignature 1`.
* `Masking.word_refresh_not_isSNI`: the result for words, Boolean masking, and circuits without a
  right shift.
* `Masking.word_refresh_not_isSNI_add`: the same result for arithmetic masking modulo `2 ^ k`.
* `Masking.IsSNI.map_value`: a gate-wise projection of the values keeps strong non-interference.

## The proof for bits

Fix an input. Each wire is a constant, or it is one output share up to a complement
(`Masking.wire_rigid`). Each random bit is thus one output share up to a complement.
There are at most `n - 1` random bits. Thus one output share `j` is not a random bit.
The first gate that computes the output share `j` reads at most `n - 2` other output shares.
But each `n - 1` output shares are independent. This is a contradiction.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Circuits on bits -/

section Closure

variable {σ : Signature.{0}} {N m : ℕ} {R : Type*}

namespace Rigidity

/-- A wire is a constant, or it is an output share from the set `Z`, up to a complement. -/
def InClass (c : R → Fin (m + 1) → Bool) (Z : Finset (Fin (m + 1))) (f : R → Bool) : Prop :=
  (∀ r r', f r = f r') ∨ ∃ p ∈ Z, ∀ r r', f r = f r' ↔ c r p = c r' p

/-- The gates of a program cannot give an output share outside `Z`. The theorem has these hypotheses:

* `harity`: each gate has at most `m - 1` inputs.
* `hc`: for at most `m - 1` output shares `J` and one more output share `p`, two random values exist that
  agree on `J` and differ on `p`.
* `hinp`: each input wire is a constant or an output share from `Z`, up to a complement.
* `hp`: each wire of the program is already a constant or some output share, up to a complement.

The theorem only shows that this output share is in `Z`. The hypothesis `hp` comes from
`Masking.wire_rigid`. -/
theorem inClass_of_program (I : Interpretation σ Bool) (harity : ∀ op, σ.Arity op + 1 ≤ m)
    (c : R → Fin (m + 1) → Bool)
    (hc : ∀ (J : Finset (Fin (m + 1))) (p : Fin (m + 1)), J.card + 1 ≤ m → p ∉ J →
      ∃ r r', (∀ j ∈ J, c r j = c r' j) ∧ c r p ≠ c r' p)
    (Z : Finset (Fin (m + 1))) (inp : R → Fin N → Bool)
    (hinp : ∀ a, InClass c Z fun r => inp r a) {g : ℕ} (p : Program σ N g)
    (hp : ∀ w, InClass c Finset.univ fun r => p.trace I (inp r) w) :
    ∀ w, InClass c Z fun r => p.trace I (inp r) w := by
  classical
  induction p with
  | empty =>
    intro w
    cases w with
    | input a => exact hinp a
    | gate j => exact j.elim0
  | @gate g q line ih =>
    have old := ih fun w => by
      simpa only [Program.trace_gate_castSucc] using hp w.castSucc
    intro w
    cases w with
    | input a => exact hinp a
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have hval : ∀ r, (q.gate line).trace I (inp r) (.gate (Fin.last g)) =
            I line.op fun i => q.trace I (inp r) (line.wires i) := by
          intro r
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
          rfl
        rcases hp (.gate (Fin.last g)) with h | ⟨s, -, hs⟩
        · exact .inl h
        by_cases hsZ : s ∈ Z
        · exact .inr ⟨s, hsZ, hs⟩
        exfalso
        -- Each argument of the gate uses at most one output share of `Z`.
        have args : ∀ i, ∃ T ⊆ Z, T.card ≤ 1 ∧ ∀ r r', (∀ t ∈ T, c r t = c r' t) →
            q.trace I (inp r) (line.wires i) = q.trace I (inp r') (line.wires i) := by
          intro i
          rcases old (line.wires i) with h | ⟨t, ht, h⟩
          · exact ⟨∅, Finset.empty_subset _, by simp, fun r r' _ => h r r'⟩
          · exact ⟨{t}, Finset.singleton_subset_iff.mpr ht, by simp,
              fun r r' hr => (h r r').mpr (hr t (Finset.mem_singleton_self t))⟩
        choose T hTZ hTc hT using args
        have hJ : (Finset.univ.biUnion T).card + 1 ≤ m := by
          have h1 : (Finset.univ.biUnion T).card ≤ Finset.univ.card * 1 :=
            Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hTc i
          rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one] at h1
          have := harity line.op
          omega
        obtain ⟨r, r', hr, hne⟩ := hc _ s hJ (fun hmem => by
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
          exact hsZ (hTZ i hi))
        refine hne ((hs r r').mp ?_)
        refine (hval r).trans (Eq.trans ?_ (hval r').symm)
        congr 1
        funext i
        exact hT i r r' fun t ht => hr t (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩)
      · have h := old (.gate j)
        have e : (fun r => q.trace I (inp r) (.gate j)) =
            fun r => (q.gate line).trace I (inp r) (.gate j.castSucc) :=
          funext fun r => (Program.trace_gate_castSucc q line I (inp r) (.gate j)).symm
        exact e ▸ h

end Rigidity

end Closure

open Rigidity

/-- **No refresh with the minimal randomness on bits.**
Let `n ≥ 4`. Let each gate have at most `n - 2` inputs and compute an arbitrary function on bits.
Then a circuit with at most `n - 1` random bits is not a correct `(n - 1)`-SNI refresh of `n`
shares. -/
theorem not_isSNI_of_arity_le {σ : Signature.{0}} {n : ℕ} (hn : 4 ≤ n)
    (I : Interpretation σ Bool) (harity : ∀ op, σ.Arity op + 2 ≤ n)
    (c : MaskedCircuit σ (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hI : Implements (c.toGadget I) (boolEncoding n) (boolEncoding n) (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget I) (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro hS
  rw [Nat.add_sub_cancel] at hS
  have hm : 3 ≤ m := by omega
  let x : Fin (m + 1) → Bool := fun _ => false
  let out : (Fin c.randCount → Bool) → Fin (m + 1) → Bool :=
    fun r => (c.toGadget I).output (fun _ => x) r 0
  have hR : Fintype.card (Fin c.randCount → Bool) ≤ 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have change := fun J p (hJ : J.card + 1 ≤ m) (hp : p ∉ J) =>
    (hS.minRefresh hm hI hR).exists_change x J hJ hp
  have rigid := fun w => wire_rigid hm hS hI hR w x
  let Z : Finset (Fin (m + 1)) := Finset.univ.filter fun j =>
    ∃ q, ∀ r r' : Fin c.randCount → Bool, r q = r' q ↔ out r j = out r' j
  -- One output share is not a random bit.
  obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ Z := by
    by_contra hall
    push Not at hall
    have hall : ∀ j, ∃ q, ∀ r r' : Fin c.randCount → Bool, r q = r' q ↔ out r j = out r' j :=
      fun j => (Finset.mem_filter.mp (hall j)).2
    choose q hq using hall
    have inj : Function.Injective q := by
      intro j j' he
      by_contra hne
      obtain ⟨r, r', hr, hd⟩ := change {j'} j (by rw [Finset.card_singleton]; omega)
        (by simpa using hne)
      exact hd ((hq j r r').mp (he ▸ (hq j' r r').mpr (hr j' (Finset.mem_singleton_self j'))))
    have := Fintype.card_le_of_injective q inj
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega
  have hinp : ∀ a, InClass out Z fun r => c.inputVec (fun _ => x) r a := by
    intro a
    cases ha : c.src a with
    | inl p =>
      left
      intro r r'
      simp only [MaskedCircuit.inputVec, ha]
    | inr q =>
      rcases rigid (some (.input a)) with h | ⟨p, h⟩
      · exact .inl h
      · refine .inr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, q, fun r r' => ?_⟩, h⟩
        rw [← c.toGadget_wire_input_rand I (fun _ => x) r a q ha,
          ← c.toGadget_wire_input_rand I (fun _ => x) r' a q ha]
        exact h r r'
  have all := inClass_of_program I (fun op => by have := harity op; omega) out change Z
    (fun r => c.inputVec (fun _ => x) r) hinp c.program (fun w => by
      rcases rigid (some w) with h | ⟨p, h⟩
      · exact .inl h
      · exact .inr ⟨p, Finset.mem_univ p, h⟩)
  have hout : InClass out Z fun r => out r j₀ := by
    change InClass out Z fun r => c.wireValue I (fun _ => x) r (c.out 0 j₀)
    cases c.out 0 j₀ with
    | none => exact .inl fun _ _ => rfl
    | some w => exact all w
  rcases hout with h | ⟨p, hp, h⟩
  · obtain ⟨r, r', -, hd⟩ := change ∅ j₀ (by rw [Finset.card_empty]; omega)
      (Finset.notMem_empty _)
    exact hd (h r r')
  · obtain ⟨r, r', hr, hd⟩ := change {p} j₀ (by rw [Finset.card_singleton]; omega) (by
      rw [Finset.mem_singleton]
      rintro rfl
      exact hj₀ hp)
    exact hd ((h r r').mpr (hr p (Finset.mem_singleton_self p)))

/-- **Bits, with the gates NOT, XOR, and AND.** A correct `(n - 1)`-SNI refresh of `n ≥ 4` shares
needs at least `n` random bits. -/
theorem bool_refresh_not_isSNI {n : ℕ} (hn : 4 ≤ n)
    (c : MaskedCircuit boolSignature (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hI : Implements (c.toGadget boolInterp) (boolEncoding n) (boolEncoding n)
      (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget boolInterp) (n - 1) :=
  not_isSNI_of_arity_le hn boolInterp (fun op => by cases op <;> simp <;> omega) c hr hI

/-! ### A projection of the values -/

section Projection

variable {σ : Signature.{0}} {V V' : Type*}

/-- If the projection `π` is compatible with each gate, it is compatible with each wire.
The program has no gate with an operation in `bad`. -/
theorem trace_map_value (I : Interpretation σ V) (I' : Interpretation σ V') (π : V → V')
    (bad : σ.Op → Bool)
    (h : ∀ op, bad op = false → ∀ a, π (I op a) = I' op fun i => π (a i)) {N g : ℕ}
    (p : Program σ N g) (hb : countOps p bad = 0) (v : Fin N → V) (w : Wire N g) :
    π (p.trace I v w) = p.trace I' (fun a => π (v a)) w := by
  induction p with
  | empty =>
    cases w with
    | input a => rfl
    | gate j => exact j.elim0
  | @gate g q line ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at hb
    have hop : bad line.op = false := by
      by_contra hbad
      rw [Bool.not_eq_false] at hbad
      simp [hbad] at hb
    cases w with
    | input a => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
        refine (h line.op hop _).trans ?_
        exact congrArg (I' line.op) (funext fun i => ih hb.1 (line.wires i))
      · have e := ih hb.1 (.gate j)
        rw [← Program.trace_gate_castSucc q line, ← Program.trace_gate_castSucc q line] at e
        exact e

variable {ι κ : Type*} {nI nO : ℕ} [Inhabited V] [Inhabited V']

/-- The projection of the value of a wire of a masked circuit. -/
theorem MaskedCircuit.toGadget_map_value (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V)
    (I' : Interpretation σ V') (π : V → V') (bad : σ.Op → Bool)
    (h : ∀ op, bad op = false → ∀ a, π (I op a) = I' op fun i => π (a i))
    (hd : π default = default) (hb : c.countOps bad = 0) (w) (x : ι → Fin nI → V)
    (r : Fin c.randCount → V) :
    π ((c.toGadget I).wire w x r) =
      (c.toGadget I').wire w (fun i j => π (x i j)) (fun q => π (r q)) := by
  cases w with
  | none => exact hd
  | some w =>
    refine (trace_map_value I I' π bad h c.program hb _ w).trans ?_
    change _ = c.program.trace I' _ w
    congr 1
    funext a
    simp only [MaskedCircuit.inputVec]
    cases c.src a <;> rfl

variable [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']

/-- **A projection keeps strong non-interference.** The projection `π` is compatible with the gates
of the circuit, it maps `default` to `default`, it has a right inverse `s`, and it maps a uniform value
to a uniform value. The condition on `default` is for an output share without a wire. -/
theorem IsSNI.map_value {c : MaskedCircuit σ ι κ nI nO} {I : Interpretation σ V}
    (I' : Interpretation σ V') (π : V → V') (bad : σ.Op → Bool)
    (h : ∀ op, bad op = false → ∀ a, π (I op a) = I' op fun i => π (a i))
    (hd : π default = default) (hb : c.countOps bad = 0) (hu : IsUniform π)
    (s : V' → V) (hs : ∀ b, π (s b) = b) {t : ℕ} (hS : IsSNI (c.toGadget I) t) :
    IsSNI (c.toGadget I') t := by
  intro P O hPO
  obtain ⟨S, hc, hsim⟩ := hS P O hPO
  refine ⟨S, hc, fun x x' hx => ?_⟩
  obtain ⟨e, he⟩ := (hsim (fun i j => s (x i j)) (fun i j => s (x' i j))
    (fun i j hj => congrArg s (hx i j hj))).exists_equiv
  let Q := P ∪ (c.toGadget I').outWires O
  let lift : (Fin c.randCount → V) → Fin c.randCount → V' := fun r q => π (r q)
  have proj : ∀ (z : ι → Fin nI → V') r (w : Q),
      π ((c.toGadget I).wire w.1 (fun i j => s (z i j)) r) =
        (c.toGadget I').obs Q z (lift r) w := by
    intro z r w
    refine (c.toGadget_map_value I I' π bad h hd hb w.1 _ r).trans ?_
    simp only [hs]
    rfl
  have mid : SameDist (fun r => (c.toGadget I').obs Q x (lift r))
      (fun r => (c.toGadget I').obs Q x' (lift r)) := by
    refine sameDist_of_equiv e fun r => funext fun w => ?_
    rw [← proj, ← proj]
    exact congrArg π (congrFun (he r) w)
  have uniform : SameDist lift (fun r : Fin c.randCount → V' => r) :=
    sameDist_pi (f := fun _ => π) (g := fun _ => id)
      fun _ => hu.sameDist (isUniform_of_bijective Function.bijective_id)
  have ends : ∀ z, SameDist (fun r => (c.toGadget I').obs Q z (lift r))
      ((c.toGadget I').obs Q z) := fun z => uniform.comp ((c.toGadget I').obs Q z)
  exact (ends x).symm.trans (mid.trans (ends x'))

end Projection

/-! ### Words without a right shift -/

section Lsb

variable {k : ℕ}

/-- The lowest bit of a word. -/
def lsb (x : BitVec k) : Bool := x.getLsbD 0

/-- The right shifts of the word basis by one or more positions. -/
def WordOp.isShr : WordOp k → Bool
  | .shr s => decide (s ≠ 0)
  | _ => false

/-- The operation on the lowest bits. The right shift `.shr s` has the value of the argument for `s = 0`
and the value `false` for `s > 0`. This value is correct in these cases:

* for `k = 1`: for each `s`;
* for `k > 1`: for `s = 0` and for `s ≥ k`.

For `0 < s < k` the lowest bit of the result is the bit `s` of the argument, and it is not a function of
the lowest bit of the argument. -/
def lsbInterp (k : ℕ) : Interpretation (wordSignature k) Bool
  | .const c, _ => lsb c
  | .not, x => !x 0
  | .neg, x => x 0
  | .shl s, x => decide (s = 0) && x 0
  | .shr s, x => decide (s = 0) && x 0
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1
  | .add, x => x 0 ^^ x 1
  | .sub, x => x 0 ^^ x 1

theorem lsb_xor (x y : BitVec k) : lsb (x ^^^ y) = (lsb x ^^ lsb y) := by
  simp [lsb]

theorem lsb_add (hk : 0 < k) (x y : BitVec k) : lsb (x + y) = (lsb x ^^ lsb y) := by
  simp [lsb, BitVec.getLsbD_add hk]

/-- For `k > 0`, the lowest bit of each operation other than a right shift by one or more positions is a
function of the lowest bits of the arguments. -/
theorem lsb_wordInterp (hk : 0 < k) (op : WordOp k) (h : op.isShr = false)
    (a : Fin ((wordSignature k).Arity op) → BitVec k) :
    lsb (wordInterp k op a) = lsbInterp k op fun i => lsb (a i) := by
  cases op with
  | const c => rfl
  | not => simp [wordInterp, lsbInterp, lsb, hk]
  | neg => simp [wordInterp, lsbInterp, lsb, BitVec.getLsbD_neg]
  | shl s =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [wordInterp, lsbInterp, lsb]
    · simp [wordInterp, lsbInterp, lsb, hs, hs.ne']
  | shr s =>
    obtain rfl : s = 0 := by simpa [WordOp.isShr] using h
    simp [wordInterp, lsbInterp, lsb]
  | xor => exact lsb_xor _ _
  | and => simp [wordInterp, lsbInterp, lsb]
  | or => simp [wordInterp, lsbInterp, lsb]
  | add => exact lsb_add hk _ _
  | sub =>
    change lsb (a 0 - a 1) = (lsb (a 0) ^^ lsb (a 1))
    have e := lsb_add hk (a 0 - a 1) (a 1)
    rw [BitVec.sub_add_cancel] at e
    rw [e]
    cases lsb (a 0 - a 1) <;> cases lsb (a 1) <;> rfl

/-- For words of one bit, each operation is a function of the lowest bits of the arguments. -/
theorem lsb_wordInterp_one (op : WordOp 1) (a : Fin ((wordSignature 1).Arity op) → BitVec 1) :
    lsb (wordInterp 1 op a) = lsbInterp 1 op fun i => lsb (a i) := by
  by_cases h : op.isShr = false
  · exact lsb_wordInterp Nat.one_pos op h a
  · cases op with
    | shr s =>
      have hs : s ≠ 0 := by simpa [WordOp.isShr] using h
      have hz : (a 0).getLsbD s = false := BitVec.getLsbD_of_ge _ _ (Nat.one_le_iff_ne_zero.mpr hs)
      simp [wordInterp, lsbInterp, lsb, hs, hz]
    | _ => exact absurd rfl h

/-- For `k > 0`: a word with a given lowest bit. For `k = 0` there is only one word, and its lowest bit
is `false`. -/
def ofLsb (k : ℕ) (b : Bool) : BitVec k := if b then BitVec.ofNat k 1 else BitVec.ofNat k 0

theorem lsb_ofLsb (hk : 0 < k) (b : Bool) : lsb (ofLsb k b) = b := by
  cases b
  · simp [ofLsb, lsb]
  · simp [ofLsb, lsb, hk]

/-- The lowest bit of a uniform word is uniform. -/
theorem isUniform_lsb (hk : 0 < k) : IsUniform (lsb (k := k)) := by
  have one : lsb (ofLsb k true) = true := lsb_ofLsb hk true
  let e : BitVec k ≃ BitVec k :=
    { toFun := fun x => x ^^^ ofLsb k true
      invFun := fun x => x ^^^ ofLsb k true
      left_inv := fun x => by simp [BitVec.xor_assoc]
      right_inv := fun x => by simp [BitVec.xor_assoc] }
  have flip : ∀ v, count (lsb (k := k)) v = count (lsb (k := k)) (!v) := by
    intro v
    rw [← count_comp_equiv e lsb v]
    unfold count
    congr 1
    ext x
    have : lsb (e x) = !lsb x := by
      change lsb (x ^^^ ofLsb k true) = _
      rw [lsb_xor, one, Bool.xor_true]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, this]
    cases lsb x <;> cases v <;> simp
  have total := sum_count (lsb (k := k))
  rw [Fintype.sum_bool] at total
  have h := flip true
  intro v
  rw [Fintype.card_bool]
  cases v
  · rw [Bool.not_true] at h
    omega
  · rw [Bool.not_true] at h
    omega

/-- The result for words with an encoding whose lowest bit is the XOR of the lowest bits of the
shares. -/
private theorem word_not_isSNI_of_decode {n : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (bad : WordOp k → Bool)
    (hop : ∀ op, bad op = false → ∀ a, lsb (wordInterp k op a) = lsbInterp k op fun i => lsb (a i))
    (hbad : c.countOps bad = 0) (enc : Encoding n (BitVec k))
    (henc : ∀ y, lsb (enc.decode y) = (boolEncoding n).decode fun j => lsb (y j))
    (hI : Implements (c.toGadget (wordInterp k)) enc enc (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget (wordInterp k)) (n - 1) := by
  intro hS
  have hd : lsb (default : BitVec k) = default := by
    change (BitVec.getLsbD (0 : BitVec k) 0) = false
    simp
  have hmap := hS.map_value (lsbInterp k) lsb bad hop hd hbad (isUniform_lsb hk)
    (ofLsb k) (lsb_ofLsb hk)
  refine not_isSNI_of_arity_le hn (lsbInterp k) (fun op => by cases op <;> simp <;> omega) c hr
    ?_ hmap
  intro x r l
  have e := congrArg lsb (hI (fun i j => ofLsb k (x i j)) (fun q => ofLsb k (r q)) l)
  rw [henc, henc] at e
  simp only [lsb_ofLsb hk, Gadget.output_apply] at e
  obtain rfl : l = 0 := Subsingleton.elim _ _
  refine Eq.trans ?_ e
  congr 1
  funext j
  refine Eq.symm ((c.toGadget_map_value (wordInterp k) (lsbInterp k) lsb bad hop hd hbad
    _ _ _).trans ?_)
  simp only [lsb_ofLsb hk]
  rfl

private theorem lsb_xorSum {n : ℕ} (y : Fin n → BitVec k) :
    lsb ((xorEncoding n k).decode y) = (boolEncoding n).decode fun j => lsb (y j) := by
  have aux : ∀ l : List (BitVec k), lsb (l.foldr (· ^^^ ·) 0) = (l.map lsb).foldr xor false := by
    intro l
    induction l with
    | nil => simp [lsb]
    | cons a l ih => rw [List.foldr_cons, lsb_xor, ih, List.map_cons, List.foldr_cons]
  change lsb (xorSum y) = _
  rw [xorSum, aux, List.map_ofFn]
  rfl

/-- **Words of one bit.** Let `n ≥ 4`. A circuit with arbitrary gates of `wordSignature 1` and with
at most `n - 1` random bits is not a correct `(n - 1)`-SNI refresh of `n` Boolean shares. -/
theorem word_one_refresh_not_isSNI {n : ℕ} (hn : 4 ≤ n)
    (c : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hI : Implements (c.toGadget (wordInterp 1)) (xorEncoding n 1) (xorEncoding n 1)
      (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget (wordInterp 1)) (n - 1) := by
  refine word_not_isSNI_of_decode hn Nat.one_pos c hr (fun _ => false)
    (fun op _ => lsb_wordInterp_one op) ?_ _ lsb_xorSum hI
  have none : ∀ {N g : ℕ} (p : Program (wordSignature 1) N g), countOps p (fun _ => false) = 0 := by
    intro N g p
    induction p with
    | empty => rfl
    | gate q line ih => rw [countOps_gate, ih]; rfl
  exact none c.program

/-- **Words and Boolean masking.** Let `n ≥ 4` and `k ≥ 1`. A circuit without a right shift and
with at most `n - 1` random words is not a correct `(n - 1)`-SNI refresh of `n` Boolean shares.
The circuit can use each other gate of `wordSignature k`, for example the addition modulo `2 ^ k`,
the bitwise AND, and the left shift. -/
theorem word_refresh_not_isSNI {n : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hshr : c.countOps WordOp.isShr = 0)
    (hI : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget (wordInterp k)) (n - 1) :=
  word_not_isSNI_of_decode hn hk c hr WordOp.isShr (lsb_wordInterp hk) hshr _ lsb_xorSum hI

/-- **Words and arithmetic masking.** The same result for the encoding with the sum modulo
`2 ^ k`. -/
theorem word_refresh_not_isSNI_add {n : ℕ} (hn : 4 ≤ n) (hk : 0 < k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (hr : c.randCount + 1 ≤ n)
    (hshr : c.countOps WordOp.isShr = 0)
    (hI : Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (addEncoding n (BitVec k)) (fun s _ => s 0)) :
    ¬ IsSNI (c.toGadget (wordInterp k)) (n - 1) := by
  refine word_not_isSNI_of_decode hn hk c hr WordOp.isShr (lsb_wordInterp hk) hshr _
    (fun y => ?_) hI
  have aux : ∀ l : List (BitVec k), lsb l.sum = (l.map lsb).foldr xor false := by
    intro l
    induction l with
    | nil => simp [lsb]
    | cons a l ih => rw [List.sum_cons, lsb_add hk, ih, List.map_cons, List.foldr_cons]
  change lsb (∑ j, y j) = _
  rw [← List.sum_ofFn, aux, List.map_ofFn]
  rfl

end Lsb

end Masking
