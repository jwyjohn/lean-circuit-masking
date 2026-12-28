/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Checks

/-!
# Checking probing security

Compare each secret with the secret decoded from the default input shares.
This reference experiment has a sample even when the encoding is not surjective.
-/

@[expose] public section

namespace Masking.FastCheck

variable {ι κ : Type*} {V R W T : Type} {n o m q : ℕ}
variable [Fintype ι] [DecidableEq V]

/-- Enumerate the sharings of one tuple of secrets. -/
def sharings (enc : Encoding n V) (inputs : Samples (ι → Fin n → V)) (s : ι → V) :
    Samples (∀ i, enc.Sharing (s i)) :=
  (inputs.select fun x => ∀ i, enc.decode (x i) = s i).map
    (Equiv.subtypePiEquivPi (p := fun i x => enc.decode x = s i))

variable [Inhabited V] [DecidableEq W] [Fintype W]

/-- Evaluate all sharings and random assignments once. Compare the histograms
for probe sets of maximal size with the reference histogram. -/
def probing (enc : Encoding n V) (inputs : Samples (ι → Fin n → V))
    (secrets : (ι → V) ≃ Fin m) (digit : V ≃ Fin q) (rand : Samples R)
    (wires : Samples W) (run : (ι → Fin n → V) → R → T) (read : T → W → V) (t : ℕ) : Bool :=
  let rows := table secrets fun s =>
    ((sharings enc inputs s).prod rand).values.map fun p =>
      run (fun i => (p.1 i).val) p.2
  let reference := rows.get (fun _ => enc.decode (fun _ => default))
  exactSize (min t (Fintype.card W)) fun P : Finset W =>
    let ws : Samples P := wires.select (· ∈ P)
    let base := frequencies digit read P ws reference
    (Samples.ofIndex secrets).values.all fun s =>
      let other := rows.get s
      base.map (· * other.length) ==
        (frequencies digit read P ws other).map (· * reference.length)

variable [DecidableEq ι] [Fintype V] [Fintype R] [Nonempty R]

omit [DecidableEq W] [Fintype W] in
private theorem reference_iff (enc : Encoding n V) (G : Gadget ι κ n o V R W) (P : Finset W) :
    let sample (s : ι → V) (p : (∀ i, enc.Sharing (s i)) × R) :=
      G.obs P (fun i => (p.1 i).val) p.2
    (∀ s, SameDist (sample (fun _ => enc.decode (fun _ => default))) (sample s)) ↔
      ∀ s s', SameDist (sample s) (sample s') := by
  intro sample
  let mid : ι → V := fun _ => enc.decode (fun _ => default)
  let _ : Nonempty (∀ i, enc.Sharing (mid i)) := ⟨fun _ => ⟨fun _ => default, rfl⟩⟩
  exact ⟨fun h s s' => (h s).symm.trans (h s'), fun h => h mid⟩

/-- The reference comparisons decide the probing definition for any input encoding. -/
theorem probing_iff (G : Gadget ι κ n o V R W) (enc : Encoding n V)
    (inputs : Samples (ι → Fin n → V)) (secrets : (ι → V) ≃ Fin m)
    (digit : V ≃ Fin q) (rand : Samples R) (wires : Samples W)
    (run : (ι → Fin n → V) → R → T) (read : T → W → V)
    (hrun : ∀ x r w, read (run x r) w = G.wire w x r) (t : ℕ) :
    probing enc inputs secrets digit rand wires run read t = true ↔ IsProbingSecure G enc t := by
  unfold probing IsProbingSecure
  apply maximal_iff
  · intro P
    simp only [List.all_eq_true, Samples.mem, true_implies, table_get, beq_iff_eq,
      List.length_map, frequencies_scaled, hrun]
    exact reference_iff enc G P
  · intro P Q h hQ s s'
    exact (hQ s s').comp (Finset.restrict₂ (π := fun _ => V) h)

end Masking.FastCheck
