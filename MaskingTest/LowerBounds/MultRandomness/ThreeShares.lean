/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# A test of second-order non-interference for circuits with three shares

The decision procedure of `Masking.IsNI` examines each set of wires. It is too slow for a circuit with
19 gates. The function `isNI2` examines the sets with one wire and with two wires only.

* The theorem `isNI_two_of_isNI2` says that the test is sound: if the value is `true`, then the
  circuit is 2-NI. The kernel checks this proof.
* The `#guard` commands compute the value of `isNI2`. The compiler evaluates them. They are not
  proofs.

The library has a proof that `Masking.MultRandomness.and32` is 2-NI
(`Masking.MultRandomness.and32_isNI`). This proof does not use `isNI2`. The test is an independent
check of the same statement.
-/

namespace MaskingTest.MultRandomness

open Masking Masking.MultRandomness Cslib.Circuits

/-! ### Numbers for the inputs, the random bits, and the wires -/

/-- The circuits of this file: two inputs, one output, three shares, operations on bits. -/
abbrev Circuit3 := MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3

/-- A number below `2 ^ m` for each vector of `m` bits. -/
def bitsEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

/-- The number of the inputs of a circuit: two inputs with three shares. -/
abbrev inputs3 : ℕ := 2 ^ (2 * 3)

/-- A number below 64 for each input of a circuit. -/
def inputEquiv : Fin inputs3 ≃ (Fin 2 → Fin 3 → Bool) :=
  ((bitsEquiv (2 * 3)).trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool)).symm).trans
    (Equiv.curry _ _ _)

/-- The number of the wires of a circuit. The last number is the constant wire `none`. -/
abbrev wireCount (c : Circuit3) : ℕ := c.inputCount + c.size + 1

/-- The wire with the number `w`. -/
def wireAt (c : Circuit3) (w : Fin (wireCount c)) : Option (Wire c.inputCount c.size) :=
  resolve c.inputCount c.size w.val

theorem wireAt_surjective (c : Circuit3) : Function.Surjective (wireAt c) := by
  rintro (_ | w)
  · refine ⟨Fin.last _, Option.not_isSome_iff_eq_none.mp fun h => ?_⟩
    exact Nat.lt_irrefl _ ((resolve_isSome_iff _ _ _).mp h)
  · have h := (resolve_isSome_iff c.inputCount c.size (Wire.toId w)).mp (by rw [resolve_toId]; rfl)
    exact ⟨⟨Wire.toId w, Nat.lt_succ_of_lt h⟩, resolve_toId w⟩

/-! ### The test -/

/-- The value of each wire for each input and each value of the randomness. -/
abbrev Table (c : Circuit3) : Type :=
  Vector (Vector (Vector Bool (wireCount c)) (2 ^ c.randCount)) inputs3

/-- The table of a circuit. -/
def table (c : Circuit3) : Table c :=
  Vector.ofFn fun x => Vector.ofFn fun r => Vector.ofFn fun w =>
    (c.toGadget boolInterp).wire (wireAt c w) (inputEquiv x) (bitsEquiv _ r)

/-- The counts of the four values of a pair of wires, for each input. -/
def counts {c : Circuit3} (t : Table c) (w v : Fin (wireCount c)) :
    Vector (ℕ × ℕ × ℕ × ℕ) inputs3 :=
  Vector.ofFn fun x =>
    let n := count fun r : Fin (2 ^ c.randCount) => (t[x][r][w], t[x][r][v])
    (n (false, false), n (false, true), n (true, false), n (true, true))

/-- The shares of the input `u` in the set with the number `S`. -/
def shares (S : Fin inputs3) (u : Fin 2) : Finset (Fin 3) :=
  Finset.univ.filter fun j => inputEquiv S u j = true

/-- The input `x` with the value zero for each share that is not in the set `S`. -/
def keep (S x : Fin inputs3) : Fin inputs3 :=
  inputEquiv.symm fun u j => inputEquiv S u j && inputEquiv x u j

/-- All values of `keep`. -/
def keepTable : Vector (Vector (Fin inputs3) inputs3) inputs3 :=
  Vector.ofFn fun S => Vector.ofFn fun x => keep S x

/-- The counts depend only on the shares in the set `S`. -/
def dependsOnly (h : Vector (ℕ × ℕ × ℕ × ℕ) inputs3) (S : Fin inputs3) : Bool :=
  (List.finRange inputs3).all fun x => h[x] == h[keepTable[S][x]]

/-- The sets with at most `k` shares of each input. -/
def sets (k : ℕ) : List (Fin inputs3) :=
  (List.finRange inputs3).filter fun S => decide (∀ u, (shares S u).card ≤ k)

/-- Each wire is simulatable from at most one share of each input. -/
def singlesOk {c : Circuit3} (t : Table c) : Bool :=
  let s := sets 1
  (List.finRange (wireCount c)).all fun w =>
    let h := counts t w w
    s.any (dependsOnly h)

/-- Each pair of different wires is simulatable from at most two shares of each input. -/
def pairsOk {c : Circuit3} (t : Table c) : Bool :=
  let s := sets 2
  (List.finRange (wireCount c)).all fun w => (List.finRange (wireCount c)).all fun v =>
    if v < w then
      let h := counts t w v
      s.any (dependsOnly h)
    else true

/-- The test of second-order non-interference. -/
def isNI2 (c : Circuit3) : Bool :=
  let t := table c
  singlesOk t && pairsOk t

/-! ### The test is sound -/

section Sound

variable {c : Circuit3}

theorem card_shares_le {k : ℕ} {S : Fin inputs3} (h : S ∈ sets k) (u : Fin 2) :
    (shares S u).card ≤ k :=
  of_decide_eq_true (List.mem_filter.mp h).2 u

theorem keep_eq_of_agreeOn {S x x' : Fin inputs3}
    (h : AgreeOn (shares S) (inputEquiv x) (inputEquiv x')) : keep S x = keep S x' := by
  refine congrArg inputEquiv.symm (funext fun u => funext fun j => ?_)
  cases hS : inputEquiv S u j with
  | false => simp
  | true => simp [h u j (by simp [shares, hS])]

theorem simulatable_of_dependsOnly {w v : Fin (wireCount c)} {S : Fin inputs3}
    (h : dependsOnly (counts (table c) w v) S = true) :
    Simulatable (fun x r => ((c.toGadget boolInterp).wire (wireAt c w) x r,
      (c.toGadget boolInterp).wire (wireAt c v) x r)) (shares S) := by
  have hkeep (x : Fin inputs3) :
      (counts (table c) w v)[x] = (counts (table c) w v)[keep S x] := by
    have hx := List.all_eq_true.mp h x (List.mem_finRange x)
    simpa [keepTable] using hx
  intro y y' hy
  obtain ⟨x, rfl⟩ := inputEquiv.surjective y
  obtain ⟨x', rfl⟩ := inputEquiv.surjective y'
  have hc : (counts (table c) w v)[x] = (counts (table c) w v)[x'] :=
    (hkeep x).trans ((congrArg (fun z : Fin inputs3 => (counts (table c) w v)[z])
      (keep_eq_of_agreeOn hy)).trans (hkeep x').symm)
  simp only [counts, table, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Prod.mk.injEq] at hc
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hc
  intro o
  rw [← count_comp_equiv (bitsEquiv c.randCount), ← count_comp_equiv (bitsEquiv c.randCount)]
  refine congrArg (· * _) ?_
  obtain ⟨_ | _, _ | _⟩ := o
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- The test is sound: a circuit that passes the test is second-order non-interfering. -/
theorem isNI_two_of_isNI2 (h : isNI2 c = true) : IsNI (c.toGadget boolInterp) 2 := by
  obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
  have single (w : Fin (wireCount c)) : ∃ S, (∀ u, (shares S u).card ≤ 1) ∧
      dependsOnly (counts (table c) w w) S = true := by
    obtain ⟨S, hS, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp h₁ w (List.mem_finRange w))
    exact ⟨S, card_shares_le hS, hd⟩
  have pair (w v : Fin (wireCount c)) (hlt : v < w) : ∃ S, (∀ u, (shares S u).card ≤ 2) ∧
      dependsOnly (counts (table c) w v) S = true := by
    have hv := List.all_eq_true.mp (List.all_eq_true.mp h₂ w (List.mem_finRange w)) v
      (List.mem_finRange v)
    rw [ite_eq_left hlt] at hv
    obtain ⟨S, hS, hd⟩ := List.any_eq_true.mp hv
    exact ⟨S, card_shares_le hS, hd⟩
  -- The two probed wires in the sequence of their numbers.
  have ordered (w v : Fin (wireCount c)) (hlt : v < w) : ∃ S : Fin 2 → Finset (Fin 3),
      (∀ u, (S u).card ≤ 2) ∧
        Simulatable ((c.toGadget boolInterp).obs {wireAt c w, wireAt c v}) S := by
    obtain ⟨S, hS, hd⟩ := pair w v hlt
    refine ⟨shares S, hS, fun x x' hx => ?_⟩
    have hs := (simulatable_of_dependsOnly hd x x' hx).comp fun (p : Bool × Bool)
      (z : ({wireAt c w, wireAt c v} : Finset (Option (Wire c.inputCount c.size)))) =>
        if z.1 = wireAt c w then p.1 else p.2
    have he (y : Fin 2 → Fin 3 → Bool) : (c.toGadget boolInterp).obs {wireAt c w, wireAt c v} y =
        (fun (p : Bool × Bool)
          (z : ({wireAt c w, wireAt c v} : Finset (Option (Wire c.inputCount c.size)))) =>
            if z.1 = wireAt c w then p.1 else p.2) ∘
          fun r => ((c.toGadget boolInterp).wire (wireAt c w) y r,
            (c.toGadget boolInterp).wire (wireAt c v) y r) := by
      funext r z
      obtain ⟨z, hz⟩ := z
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [Gadget.obs]
      · obtain rfl := Finset.mem_singleton.mp hz
        by_cases hwv : wireAt c v = wireAt c w <;> simp [Gadget.obs, hwv]
    rw [he x, he x']
    exact hs
  intro P hP
  have hcard : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases hcard with h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    exact isNI_zero _ ∅ (by simp)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨w, rfl⟩ := wireAt_surjective c a
    obtain ⟨S, hS, hd⟩ := single w
    refine ⟨shares S, by simpa using hS, fun x x' hx => ?_⟩
    have hs := (simulatable_of_dependsOnly hd x x' hx).comp fun (p : Bool × Bool)
      (_ : ({wireAt c w} : Finset (Option (Wire c.inputCount c.size)))) => p.1
    have he (y : Fin 2 → Fin 3 → Bool) : (c.toGadget boolInterp).obs {wireAt c w} y =
        (fun (p : Bool × Bool)
          (_ : ({wireAt c w} : Finset (Option (Wire c.inputCount c.size)))) => p.1) ∘
          fun r => ((c.toGadget boolInterp).wire (wireAt c w) y r,
            (c.toGadget boolInterp).wire (wireAt c w) y r) := by
      funext r z
      obtain ⟨z, hz⟩ := z
      obtain rfl := Finset.mem_singleton.mp hz
      rfl
    rw [he x, he x']
    exact hs
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨w, rfl⟩ := wireAt_surjective c a
    obtain ⟨v, rfl⟩ := wireAt_surjective c b
    rw [h]
    rcases lt_trichotomy v w with hlt | rfl | hlt
    · exact ordered w v hlt
    · exact absurd rfl hab
    · rw [Finset.pair_comm]
      exact ordered v w hlt

end Sound

/-! ### Evaluations -/

-- The number of the sets of shares: `4 * 4` for at most one share, `7 * 7` for at most two shares.
#guard (sets 1).length = 16
#guard (sets 2).length = 49

-- The AND gadget with three shares and two random bits.
#guard isNI2 and32

/-- A part of `and32` with a bad sequence of the additions: `c₀ = ((a₀b₀ ⊕ a₀b₂) ⊕ a₂b₀) ⊕ r₀`.
The sum without `r₀` is a wire. It needs two shares of the first input.
This is a negative control for the test of one wire. -/
def and32BadBody : BuildM boolSignature (2 * 3 + 2) (List (List WireId)) := do
  let a := shareId 3 0
  let b := shareId 3 1
  let r₀ ← freshRand (randId 2 3 0)
  let r₁ ← freshRand (randId 2 3 0)
  let p₀₀ ← Bit.and (a 0) (b 0)
  let p₀₂ ← Bit.and (a 0) (b 2)
  let p₂₀ ← Bit.and (a 2) (b 0)
  let u ← Bit.xor p₀₀ p₀₂
  let u ← Bit.xor u p₂₀
  let c₀ ← Bit.xor u r₀
  pure [[c₀, r₁, c₀]]

/-- The circuit of the first negative control. -/
def and32Bad : Circuit3 := MaskedCircuit.build 2 3 3 1 2 and32BadBody

#guard MaskedCircuit.buildOk 2 3 3 1 2 and32BadBody
#guard !singlesOk (table and32Bad)
#guard !isNI2 and32Bad

/-- The sum of the shares of the first input with one random bit: `((r ⊕ a₀) ⊕ a₁) ⊕ a₂`.
Each wire except the shares contains `r`. Thus one wire needs at most one share. The pair of `r` and
the last sum needs three shares. This is a negative control for the test of two wires. -/
def pairBadBody : BuildM boolSignature (2 * 3 + 1) (List (List WireId)) := do
  let a := shareId 3 0
  let r ← freshRand (randId 2 3 0)
  let u ← Bit.xor r (a 0)
  let u ← Bit.xor u (a 1)
  let u ← Bit.xor u (a 2)
  pure [[u, r, u]]

/-- The circuit of the second negative control. -/
def pairBad : Circuit3 := MaskedCircuit.build 2 3 3 1 1 pairBadBody

#guard MaskedCircuit.buildOk 2 3 3 1 1 pairBadBody
#guard singlesOk (table pairBad)
#guard !pairsOk (table pairBad)
#guard !isNI2 pairBad

end MaskingTest.MultRandomness
