/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin
public import Masking.Circuit.Execution

/-!
# Simulation of a recursive BCZ call

A recursive call has `n` outputs and `n + 1` inputs. With `p` internal probes and `o`
output probes, a total below `n` permits at most `p` input positions. At total `n`
the simulator may request up to `n` positions or the XOR of all `n + 1` inputs.
-/

@[expose] public section

namespace Masking.BCZ

variable {n k : ℕ}

abbrev Words (n k : ℕ) := Fin n → BitVec k

/-- A simulator uses selected inputs or the XOR of all inputs. -/
abbrev Request (n : ℕ) := Option (Finset (Fin n))

/-- For `p + o < n`, a set request has size at most `p`. Otherwise its bound is `n`.
A request for the total XOR is allowed exactly at `p + o = n`. -/
def Budget (n p o : ℕ) {m : ℕ} : Request m → Prop
  | none => p + o = n
  | some S => S.card ≤ if p + o < n then p else n

/-- The simulator must match inputs with the same requested information. -/
def Match (q : Request n) (x y : Words n k) : Prop :=
  match q with
  | none => xorSum x = xorSum y
  | some S => ∀ i ∈ S, x i = y i

def rest (x : Words (n + 1) k) (r : Words n k) : Words n k := fun i => x i.succ ^^^ r i

def pivot (x : Words (n + 1) k) (r : Words n k) : BitVec k := xorSum x ^^^ xorSum (rest x r)

def right (x : Words (n + 1) k) (r : Words n k) (i : Fin n) : BitVec k :=
  let a := pivot x r
  let b := rest x r i
  if n % 2 = 0 ∧ i.val = 0 then a ^^^ goubinPhi a b else goubinPhi a b

private theorem cancel (a b : BitVec k) : a ^^^ b ^^^ b = a := by
  simp [BitVec.xor_assoc]

theorem pivot_eq (x : Words (n + 1) k) (r : Words n k) :
    pivot x r = x 0 ^^^ xorSum r := by
  rw [pivot, xorSum_succ, show xorSum (rest x r) =
    xorSum (fun i : Fin n => x i.succ) ^^^ xorSum r from xorSum_xor _ _,
    BitVec.xor_assoc, ← BitVec.xor_assoc (xorSum _)]
  simp

theorem right_total (x : Words (n + 1) k) (r : Words n k) (hn : 0 < n) :
    xorSum (right x r) = xorSum x - xorSum (rest x r) := by
  cases n with
  | zero => omega
  | succ n =>
    let a := pivot x r
    let b := rest x r
    have hf := goubinPhi_foldr_xor a (List.ofFn b)
    rw [List.map_ofFn, List.length_ofFn] at hf
    have e : xorSum (right x r) = goubinPhi a (xorSum b) := by
      rw [xorSum_succ]
      change _ = goubinPhi a ((List.ofFn b).foldr (· ^^^ ·) 0)
      rw [hf, List.ofFn_succ, List.foldr_cons]
      let tail := List.ofFn (fun i : Fin n => goubinPhi a (b i.succ))
      have shift (xs : List (BitVec k)) :
          xs.foldr (· ^^^ ·) a = a ^^^ xs.foldr (· ^^^ ·) 0 := by
        induction xs with
        | nil => simp
        | cons t ts ih =>
          rw [List.foldr_cons, ih, List.foldr_cons]
          ac_rfl
      have hs : (fun i : Fin n => right x r i.succ) =
          fun i : Fin n => goubinPhi a (b i.succ) := by
        funext i
        simp [right, a, b]
      rw [hs]
      change right x r 0 ^^^ tail.foldr (· ^^^ ·) 0 =
        goubinPhi a (b 0) ^^^ tail.foldr (· ^^^ ·) _
      by_cases h : (n+1) % 2 = 0
      · rw [ite_eq_left h, shift]
        have h₀ : right x r 0 = a ^^^ goubinPhi a (b 0) := by simp [right, a, b, h]
        rw [h₀]
        ac_rfl
      · have h₀ : right x r 0 = goubinPhi a (b 0) := by simp [right, a, b, h]
        rw [ite_eq_right h, h₀]
    rw [e]
    exact congrArg (· - xorSum b) (cancel (xorSum x) (xorSum b))

private theorem xorSum_single (j : Fin n) (v : BitVec k) :
    xorSum (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [xorSum_succ]
    cases j using Fin.cases with
    | zero =>
      have hz (m : ℕ) : xorSum (fun _ : Fin m => (0 : BitVec k)) = 0 := by
        induction m with
        | zero => rfl
        | succ m ih' => rw [xorSum_succ, ih']; simp
      simp only [Fin.succ_ne_zero, ↓reduceIte, hz]
      simp
    | succ j =>
      simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj, ih]
      simp

/-- Use one coordinate to apply a permutation to the XOR. -/
private theorem move_xor (j : Fin n) (e : Equiv.Perm (BitVec k)) :
    ∃ d : Equiv.Perm (Words n k), ∀ r, xorSum (d r) = e (xorSum r) ∧
      ∀ i, i ≠ j → d r i = r i := by
  let f (r : Words n k) : Words n k :=
    fun i => r i ^^^ (if i = j then xorSum r ^^^ e (xorSum r) else 0)
  have h (r : Words n k) : xorSum (f r) = e (xorSum r) := by
    simp only [f, xorSum_xor, xorSum_single, ← BitVec.xor_assoc]
    simp
  have hf : Function.Injective f := by
    intro r s eq
    have he : xorSum r = xorSum s := e.injective (by rw [← h, ← h, eq])
    funext i
    have ht := congrFun eq i
    simp only [f, he, BitVec.xor_left_inj] at ht
    exact ht
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    fun r => ⟨h r, ?_⟩⟩
  intro i hi
  change f r i = _
  simp [f, hi]

private def xorPerm (x : BitVec k) : Equiv.Perm (BitVec k) :=
  ⟨(x ^^^ ·), (x ^^^ ·), by intro y; simp [← BitVec.xor_assoc],
    by intro y; simp [← BitVec.xor_assoc]⟩

private def subPerm (x : BitVec k) : Equiv.Perm (BitVec k) :=
  ⟨(x - ·), (x - ·), by intro y; simp, by intro y; simp⟩

private def pad (x : Words (n+1) k) : Equiv.Perm (Words n k) :=
  ⟨rest x, rest x, by intro y; funext i; simp [rest, ← BitVec.xor_assoc],
    by intro y; funext i; simp [rest, ← BitVec.xor_assoc]⟩

private theorem match_all (x y : Words (n+1) k) (h : xorSum x = xorSum y) :
    ∃ d : Equiv.Perm (Words n k), ∀ r,
      pivot x r = pivot y (d r) ∧ rest x r = rest y (d r) := by
  refine ⟨(pad x).trans (pad y).symm, fun r => ?_⟩
  have he : rest y ((pad y).symm (pad x r)) = rest x r := (pad y).apply_symm_apply _
  simp only [Equiv.trans_apply, pivot, he, h, and_self]

private theorem match_subset (x y : Words (n+1) k) (S : Finset (Fin n)) (hs : S.card < n) :
    ∃ d : Equiv.Perm (Words n k), ∀ r,
      pivot x r = pivot y (d r) ∧ ∀ i ∈ S, rest x r i = rest y (d r) i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin n)).card by simpa)
  obtain ⟨e, he⟩ := move_xor j ((xorPerm (xorSum x)).trans (xorPerm (xorSum y)).symm)
  refine ⟨(pad x).trans (e.trans (pad y).symm), fun r => ?_⟩
  have hy : rest y ((pad y).symm (e (pad x r))) = e (pad x r) := (pad y).apply_symm_apply _
  simp only [Equiv.trans_apply, pivot, hy]
  constructor
  · rw [(he _).1]
    exact ((xorPerm (xorSum y)).apply_symm_apply _).symm
  · intro i hi
    exact ((he _).2 _ (fun h => hj (h ▸ hi))).symm

private def leftTotal (x : Words (n+1) k) : Equiv.Perm (BitVec k) :=
  xorPerm (xorSum (fun i : Fin n => x i.succ))

private def rightTotal (x : Words (n+1) k) : Equiv.Perm (BitVec k) :=
  (leftTotal x).trans (subPerm (xorSum x))

private theorem leftTotal_eq (x : Words (n+1) k) (r : Words n k) :
    xorSum (rest x r) = leftTotal x (xorSum r) := xorSum_xor _ _

private theorem rightTotal_eq (x : Words (n+1) k) (r : Words n k) (hn : 0 < n) :
    xorSum (right x r) = rightTotal x (xorSum r) := by
  rw [right_total x r hn, leftTotal_eq]
  rfl

private theorem right_at {x y : Words (n+1) k} {r s : Words n k} (i : Fin n)
    (ha : pivot x r = pivot y s) (hb : rest x r i = rest y s i) :
    right x r i = right y s i := by simp only [right, ha, hb]

def LocalMatch (L : Finset ℕ) (slot : ℕ → Fin n) (x y : Words (n+1) k) (r s : Words n k) :=
  ∀ j ∈ L, x 0 = y 0 ∧ ∀ i, i ≠ slot j → r i = s i

def TailMatch (T : Finset (Fin n)) (x y : Words (n+1) k) (r s : Words n k) :=
  ∀ i ∈ T, pivot x r = pivot y s ∧ rest x r i = rest y s i

/-- Match the local observations and the requests of the two children. -/
structure Coupled (L : Finset ℕ) (slot : ℕ → Fin n) (T : Finset (Fin n))
    (A B : Request n) (x y : Words (n+1) k) (r s : Words n k) : Prop where
  masks : LocalMatch L slot x y r s
  tail : TailMatch T x y r s
  left : Match A (rest x r) (rest y s)
  right : Match B (BCZ.right x r) (BCZ.right y s)

private def Solution (k p o : ℕ) (L : Finset ℕ) (slot : ℕ → Fin n)
    (T : Finset (Fin n)) (A B : Request n) : Prop :=
  ∃ q : Request (n+1), Budget n p o q ∧ ∀ x y : Words (n+1) k, Match q x y →
    ∃ d : Equiv.Perm (Words n k), ∀ r, Coupled L slot T A B x y r (d r)

private theorem solve_total {p o : ℕ} (k : ℕ) (L : Finset ℕ) (slot : ℕ → Fin n)
    (T : Finset (Fin n)) (A B : Request n) (hl : L.card = 0) (h : p+o = n) :
    Solution k p o L slot T A B := by
  refine ⟨none, h, fun x y he => ?_⟩
  obtain ⟨d,hd⟩ := match_all x y he
  refine ⟨d, fun r => ?_⟩
  obtain ⟨ha,hb⟩ := hd r
  have hz : right x r = right y (d r) := funext fun i => right_at i ha (congrFun hb i)
  refine ⟨by simp [LocalMatch, Finset.card_eq_zero.mp hl], fun i _ => ⟨ha, congrFun hb i⟩,
    ?_, ?_⟩
  · cases A <;> simp [Match, hb]
  · cases B <;> simp [Match, hz]

private theorem solve_coords {p o : ℕ} (k : ℕ) (L : Finset ℕ) (slot : ℕ → Fin n)
    (T A B : Finset (Fin n)) (hs : T.card + A.card + B.card < n)
    (hp : p+o < n → 0 < L.card → T.card + A.card + B.card < p) :
    Solution k p o L slot T (some A) (some B) := by
  let S := T ∪ A ∪ B
  have hS : S.card ≤ T.card + A.card + B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have solve (x y : Words (n+1) k) (r s : Words n k) (hl : LocalMatch L slot x y r s)
      (ha : pivot x r = pivot y s) (hb : ∀ i ∈ S, rest x r i = rest y s i) :
      Coupled L slot T (some A) (some B) x y r s := by
    refine ⟨hl, fun i hi => ⟨ha,hb i (by simp [S,hi])⟩,
      fun i hi => hb i (by simp [S,hi]), ?_⟩
    exact fun i hi => right_at i ha (hb i (by simp [S,hi]))
  by_cases hl : L.card = 0
  · refine ⟨some ∅, by simp [Budget], fun x y _ => ?_⟩
    obtain ⟨d, hd⟩ := match_subset x y S (by omega)
    exact ⟨d, fun r => solve x y r (d r) (by simp [LocalMatch, Finset.card_eq_zero.mp hl])
      (hd r).1 (hd r).2⟩
  · let U := insert (0 : Fin (n+1)) (S.image Fin.succ)
    have hu : U.card ≤ S.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    refine ⟨some U, ?_, fun x y he => ⟨Equiv.refl _, fun r => ?_⟩⟩
    · simp only [Budget]
      split <;> omega
    · have h₀ := he 0 (by simp [U])
      refine solve x y r r (fun _ _ => ⟨h₀, fun _ _ => rfl⟩) (by simp [pivot_eq, h₀]) ?_
      intro i hi
      simp only [rest, he i.succ (by simp [U, hi])]

private theorem solve_child {p o : ℕ} (k : ℕ) (L : Finset ℕ) (slot : ℕ → Fin n)
    (A B : Request n) (F : Words (n+1) k → Equiv.Perm (BitVec k)) (hn : 0 < n)
    (hl : L.card ≤ 1) (hp : L.card ≤ p)
    (hc : ∀ (x y : Words (n+1) k) (r s : Words n k), F x (xorSum r) = F y (xorSum s) →
      Match A (rest x r) (rest y s) ∧ Match B (right x r) (right y s)) :
    Solution k p o L slot ∅ A B := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ∈ L, slot j = i := by
    by_cases h : L.Nonempty
    · obtain ⟨l,h⟩ := h
      exact ⟨slot l,fun j hj => congrArg slot (Finset.card_le_one.mp hl _ hj _ h)⟩
    · exact ⟨⟨0,hn⟩, fun j hj => (h ⟨j,hj⟩).elim⟩
  refine ⟨some (L.image (fun _ => (0 : Fin (n+1)))), ?_, fun x y he => ?_⟩
  · simp only [Budget]
    exact Finset.card_image_le.trans (by split <;> omega)
  · obtain ⟨d,hd⟩ := move_xor i ((F x).trans (F y).symm)
    refine ⟨d, fun r => ?_⟩
    have e : F x (xorSum r) = F y (xorSum (d r)) := by
      rw [(hd r).1]
      exact ((F y).apply_symm_apply _).symm
    refine ⟨?_, by simp [TailMatch], (hc x y r _ e).1, (hc x y r _ e).2⟩
    intro j hj
    rw [hi j hj]
    exact ⟨he 0 (Finset.mem_image.mpr ⟨j,hj,rfl⟩),fun l h => ((hd r).2 l h).symm⟩

/-- Combine the simulation requests of two recursive calls. -/
theorem couple {p o a b u v m : ℕ} (k : ℕ) (L : Finset ℕ) (slot : ℕ → Fin n)
    (T : Finset (Fin n)) (A B : Request n) (hn : 2 ≤ n)
    (hp : p + o ≤ n) (hpart : L.card + T.card + a + b + m ≤ p)
    (hu : u ≤ o + m) (hv : v ≤ o + m) (huv : u + v ≤ o + m + (n-2))
    (ha : a+u ≤ n-1 → Budget (n-1) a u A)
    (hb : b+v ≤ n-1 → Budget (n-1) b v B) :
    ∃ q : Request (n+1), Budget n p o q ∧ ∀ x y : Words (n+1) k, Match q x y →
      ∃ d : Equiv.Perm (Words n k), ∀ r, Coupled L slot T A B x y r (d r) := by
  by_cases h : L.card = 0 ∧ p+o = n
  · exact solve_total k L slot T A B h.1 h.2
  specialize ha (by omega)
  specialize hb (by omega)
  cases A with
  | none =>
    simp only [Budget] at ha
    cases B with
    | none => simp only [Budget] at hb; omega
    | some B =>
      simp only [Budget] at hb
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have he' : B = ∅ := Finset.card_eq_zero.mp (by split at hb <;> omega)
      subst T B
      apply solve_child k L slot _ _ leftTotal (by omega) (by omega) (by omega)
      intro x y r s e
      simp [Match, leftTotal_eq, e]
  | some A =>
    simp only [Budget] at ha
    cases B with
    | none =>
      simp only [Budget] at hb
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have he' : A = ∅ := Finset.card_eq_zero.mp (by split at ha <;> omega)
      subst T A
      apply solve_child k L slot _ _ rightTotal (by omega) (by omega) (by omega)
      intro x y r s e
      simp [Match, rightTotal_eq _ _ (by omega : 0 < n), e]
    | some B =>
      simp only [Budget] at hb
      apply solve_coords k L slot T A B
      · split at ha <;> split at hb <;> omega
      · intro h₁ h₂
        split at ha <;> split at hb <;> omega

open Word

variable {N : ℕ}

/-- The call owns the new gates and the random inputs it allocates. -/
def Region (base : ℕ) (s t : Word.State k N) (j : WireId) : Prop :=
  (N+s.size ≤ j ∧ j < N+t.size) ∨ (base+s.nextRand ≤ j ∧ j < base+t.nextRand)

def ports (n : ℕ) (s : Word.State k N) (xs : List WireId) (x : Words N k) :
    Words n k := fun i => valAt s x (xs.getD i.val 0)

def masks (n base : ℕ) (s : Word.State k N) (x : Words N k) : Words n k :=
  fun i => valAt s x (base+s.nextRand+i.val)

/-- One request meets the budget. For each pair of input tuples that agree on this
request, a permutation of the masks matches the probes in `P ∪ O` on every extension. -/
def Simulation (n r base : ℕ) (s t : Word.State k N) (xs : List WireId)
    (P O : Finset WireId) : Prop :=
  ∃ q : Request (n+1), Budget n P.card O.card q ∧
    ∀ a b : Words (n+1) k, Match q a b → ∃ d : Equiv.Perm (Words r k),
      ∀ x y : Words N k, ports (n+1) s xs x = a → ports (n+1) s xs y = b →
        masks r base s y = d (masks r base s x) →
        ∀ j ∈ P ∪ O, valAt t x j = valAt t y j

/-- The auxiliary simulation imposes the request budget only when the total is at most `n`. -/
def SimulationAux (n r base : ℕ) (s t : Word.State k N) (xs : List WireId)
    (P O : Finset WireId) : Prop :=
  ∃ q : Request (n+1), (P.card + O.card ≤ n → Budget n P.card O.card q) ∧
    ∀ a b : Words (n+1) k, Match q a b → ∃ d : Equiv.Perm (Words r k),
      ∀ x y : Words N k, ports (n+1) s xs x = a → ports (n+1) s xs y = b →
        masks r base s y = d (masks r base s x) →
        ∀ j ∈ P ∪ O, valAt t x j = valAt t y j

theorem SimulationAux.simulate {n r base : ℕ} {s t : Word.State k N} {xs : List WireId}
    {P O : Finset WireId} (h : SimulationAux n r base s t xs P O)
    (hp : P.card + O.card ≤ n) : Simulation n r base s t xs P O := by
  obtain ⟨q,hq,eq⟩ := h
  exact ⟨q,hq hp,eq⟩

private theorem split_masks {r base z : ℕ} {s v w : Word.State k N}
    (hz : z = n + (r+r)) (hr : base + s.nextRand + z ≤ N)
    (hv : v.nextRand = s.nextRand+n) (hw : w.nextRand = v.nextRand+r) :
    ∃ e : Words z k ≃ Words n k × Words r k × Words r k,
      ∀ x, e (masks z base s x) = (masks n base s x, masks r base v x, masks r base w x) := by
  subst z
  refine ⟨(Fin.appendEquiv n (r+r)).symm.trans
    ((Equiv.refl _).prodCongr (Fin.appendEquiv r r).symm), fun x => ?_⟩
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · rfl
  · change valAt s x (base+s.nextRand+(n+i.val)) = valAt v x (base+v.nextRand+i.val)
    have hi : i.val < r := i.isLt
    have h₁ : base+s.nextRand+(n+i.val) < N := by omega
    have h₂ : base+v.nextRand+i.val < N := by omega
    rw [valAt_input s x _ h₁, valAt_input v x _ h₂]
    exact congrArg x (Fin.ext (by simp [hv, Nat.add_assoc]))
  · change valAt s x (base+s.nextRand+(n+(r+i.val))) = valAt w x (base+w.nextRand+i.val)
    have hi : i.val < r := i.isLt
    have h₁ : base+s.nextRand+(n+(r+i.val)) < N := by omega
    have h₂ : base+w.nextRand+i.val < N := by omega
    rw [valAt_input s x _ h₁, valAt_input w x _ h₂]
    exact congrArg x (Fin.ext (by simp [hw, hv, Nat.add_assoc]))

theorem simulation_step {r base z m : ℕ} {s v w b t : Word.State k N}
    {xs ys zs : List WireId} {P O A B U V : Finset WireId}
    (L : Finset ℕ) (slot : ℕ → Fin n) (T : Finset (Fin n)) (hn : 2 ≤ n)
    (hp : L.card + T.card + A.card + B.card + m ≤ P.card)
    (hu : U.card ≤ O.card + m) (hv : V.card ≤ O.card + m)
    (huv : U.card + V.card ≤ O.card + m + (n-2))
    (hz : z = n + (r+r)) (hr : base+s.nextRand+z ≤ N)
    (cv : v.nextRand = s.nextRand+n) (cw : w.nextRand = v.nextRand+r)
    (ha : SimulationAux (n-1) r base v w ys A U)
    (hb : SimulationAux (n-1) r base w b zs B V)
    (hleft : ∀ x, ports n v ys x = rest (ports (n+1) s xs x) (masks n base s x))
    (hright : ∀ x, ports n w zs x = right (ports (n+1) s xs x) (masks n base s x))
    (hmatch : ∀ x y,
      LocalMatch L slot (ports (n+1) s xs x) (ports (n+1) s xs y)
        (masks n base s x) (masks n base s y) →
      TailMatch T (ports (n+1) s xs x) (ports (n+1) s xs y)
        (masks n base s x) (masks n base s y) →
      (∀ j ∈ A ∪ U, valAt w x j = valAt w y j) →
      (∀ j ∈ B ∪ V, valAt b x j = valAt b y j) →
      ∀ j ∈ P ∪ O, valAt t x j = valAt t y j) :
    SimulationAux n z base s t xs P O := by
  obtain ⟨e, he⟩ := split_masks hz hr cv cw
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  simp only [Nat.add_sub_cancel] at ha hb
  obtain ⟨q₁, hq₁, eq₁⟩ := ha
  obtain ⟨q₂, hq₂, eq₂⟩ := hb
  obtain ⟨q,hq,eq⟩ : ∃ q : Request (j+1+1),
      (P.card+O.card ≤ j+1 → Budget (j+1) P.card O.card q) ∧
      ∀ x y : Words (j+1+1) k, Match q x y →
        ∃ d : Equiv.Perm (Words (j+1) k), ∀ r, Coupled L slot T q₁ q₂ x y r (d r) := by
    by_cases h : P.card+O.card ≤ j+1
    · obtain ⟨q,hq,eq⟩ := couple k L slot T q₁ q₂ hn h hp hu hv huv hq₁ hq₂
      exact ⟨q, fun _ => hq, eq⟩
    · refine ⟨some Finset.univ, fun h' => (h h').elim, fun x y he => ?_⟩
      have hxy : x = y := funext fun i => he i (Finset.mem_univ _)
      subst y
      refine ⟨Equiv.refl _, fun r => ⟨fun _ _ => ⟨rfl, fun _ _ => rfl⟩,
        fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩⟩
      · cases q₁ <;> simp [Match]
      · cases q₂ <;> simp [Match]
  refine ⟨q,hq,fun a a' h => ?_⟩
  obtain ⟨d,hd⟩ := eq a a' h
  have choose₁ (u) := eq₁ _ _ (hd u).left
  have choose₂ (u) := eq₂ _ _ (hd u).right
  let g := d.prodShear fun u => (choose₁ u).choose.prodCongr (choose₂ u).choose
  refine ⟨e.trans (g.trans e.symm), fun x y hx hy hxy => ?_⟩
  have hg : e (masks z base s y) = g (e (masks z base s x)) := by
    rw [hxy]
    exact e.apply_symm_apply _
  rw [he, he] at hg
  have hd' : masks (j+1) base s y = d (masks (j+1) base s x) := congrArg Prod.fst hg
  have hm := hd (masks (j+1) base s x)
  refine hmatch x y ?_ ?_ ?_ ?_
  · rw [hx, hy, hd']
    exact hm.masks
  · rw [hx, hy, hd']
    exact hm.tail
  · exact (choose₁ _).choose_spec x y (by rw [hleft, hx]) (by rw [hleft, hy, hd'])
      (congrArg (fun p => p.2.1) hg)
  · exact (choose₂ _).choose_spec x y (by rw [hright, hx]) (by rw [hright, hy, hd'])
      (congrArg (fun p => p.2.2) hg)

end Masking.BCZ
