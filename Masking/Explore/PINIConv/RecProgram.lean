/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Seq
public import Masking.Explore.PINIConv.KSProgram
public import Masking.Gadgets.Linear

/-!
# Balanced arithmetic to Boolean conversion

Each internal node runs its children on disjoint blocks of shares. Append
zeros to each result and refresh it at the parent share count. A single
prefix addition combines the expanded results. Each call appends the gates
of a complete circuit and allocates a separate block of random ports.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

namespace Rec

/-- A word circuit with one sharing at each interface. -/
abbrev Circuit (n k : ℕ) := MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n

variable {k N m a b : ℕ}

/-- Each input port selects an old share or a fresh random word. -/
def source (base : ℕ) (c : Circuit m k) (xs : List WireId) (s : Word.State k N)
    (i : Fin c.inputCount) : WireId :=
  match c.src i with
  | .inl p => xs.getD p.2.val 0
  | .inr j => base + s.nextRand + j.val

/-- Append a unary circuit. Check resolution of the selected sources, the
presence of each output, the share list length and tape capacity. -/
def call (base : ℕ) (c : Circuit m k) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := fun s =>
  if h : (∀ i, (resolve N s.size (source base c xs s i)).isSome) ∧
      (∀ j, (c.out 0 j).isSome) ∧ xs.length = m ∧ base + s.nextRand + c.randCount ≤ N then
    let inp i := (resolve N s.size (source base c xs s i)).get (h.1 i)
    let ys := List.ofFn fun j => Wire.toId (appWire inp ((c.out 0 j).get (h.2.1 j)))
    (ys, ⟨s.size + c.size, appendProgram s.program inp c.program, s.ok, s.nextRand + c.randCount⟩)
  else ([], {s with ok := false})

/-- Convert a block, pad it with zeros, then apply an independent pairwise refresh. -/
def expand (base : ℕ) (z : WireId) (n : ℕ) (c : Circuit m k) (xs : List WireId) :
    BuildM (wordSignature k) N (List WireId) := do
  let ys ← call base c xs
  call base (fullRefresh n k) (ys ++ List.replicate (n - m) z)

/-- An addition program with the prefix tape length. Its gate cost excludes the shared zero. -/
structure Adder (k : ℕ) where
  /-- Gate count at the specified share count. -/
  size : ℕ → ℕ
  /-- Add two lists using the random base and the available zero wire. -/
  add : ∀ {N : ℕ}, ℕ → ℕ → WireId → List WireId → List WireId →
    BuildM (wordSignature k) N (List WireId)

/-- The prefix adder with the constant multiplication refresh. -/
def prefixAdder (k : ℕ) : Adder k :=
  ⟨fun n => ksAddGates n (ksRounds k), fun _ => ksSecAddM⟩

/-- Merge two smaller conversions by adding the two refreshed group sums. -/
def Adder.merge (op : Adder k) (base : ℕ) (z : WireId) (n : ℕ) (c : Circuit a k) (d : Circuit b k)
    (xs : List WireId) : BuildM (wordSignature k) N (List WireId) := do
  let us ← expand base z n c (xs.take a)
  let vs ← expand base z n d (xs.drop a)
  op.add n base z us vs

/-- A split using the original prefix adder. -/
abbrev merge (base : ℕ) (z : WireId) (n : ℕ) (c : Circuit a k) (d : Circuit b k)
    (xs : List WireId) : BuildM (wordSignature k) N (List WireId) :=
  (prefixAdder k).merge base z n c d xs

/-- Each internal node supplies its zero to both padding lists and the adder interface. -/
def Adder.node (op : Adder k) (n : ℕ) (c : Circuit a k) (d : Circuit b k) :
    BuildM (wordSignature k) N (List (List WireId)) := do
  let z ← Word.const 0
  let ys ← op.merge (randId 1 n 0) z n c d (shareIds n 0)
  pure [ys]

/-- Sum the cost at each internal node of the balanced split. -/
def treeSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if _h : 2 ≤ n then treeSum f (n / 2) + treeSum f (n - n / 2) + f n else 0
termination_by n
decreasing_by all_goals omega

/-- Gate cost of the two refreshes, addition and zero gate at one node. -/
def Adder.nodeGates (op : Adder k) (n : ℕ) : ℕ := 2 * (n * (n - 1)) + op.size n + 1

/-- Gate cost of one split with the original prefix adder. -/
def gates (k n : ℕ) : ℕ := 2 * (n * (n - 1)) + ksAddGates n (ksRounds k) + 1

/-- Tape length for the two refreshes and the addition at one node. -/
def words (k n : ℕ) : ℕ := 2 * (n * (n - 1) / 2) + ksAddRand n (ksRounds k)

end Rec

/-- Number of gates in the balanced A2B circuit. -/
def recA2BGates (n k : ℕ) : ℕ := Rec.treeSum (Rec.gates k) n

/-- Number of random words in the balanced A2B circuit. -/
def recA2BRand (n k : ℕ) : ℕ := Rec.treeSum (Rec.words k) n

/-- Split a nontrivial input at its midpoint. A leaf returns its input directly. -/
def Rec.Adder.a2bBody {k : ℕ} (op : Rec.Adder k) (n : ℕ) :
    BuildM (wordSignature k) (1 * n + recA2BRand n k) (List (List WireId)) :=
  if _h : 2 ≤ n then
    op.node n
      (MaskedCircuit.build 1 (n / 2) (n / 2) 1 (recA2BRand (n / 2) k) (op.a2bBody (n / 2)))
      (MaskedCircuit.build 1 (n - n / 2) (n - n / 2) 1 (recA2BRand (n - n / 2) k)
        (op.a2bBody (n - n / 2)))
  else pure [shareIds n 0]
termination_by n
decreasing_by all_goals omega

/-- Full A2B circuit with the selected addition program at every node. -/
def Rec.Adder.a2b {k : ℕ} (op : Rec.Adder k) (n : ℕ) : Rec.Circuit n k :=
  MaskedCircuit.build 1 n n 1 (recA2BRand n k) (op.a2bBody n)

/-- Balanced conversion program with the original prefix addition. -/
def recA2BBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + recA2BRand n k) (List (List WireId)) :=
  (Rec.prefixAdder k).a2bBody n

/-- Arithmetic to Boolean conversion by balanced recursion on the share count. -/
def recA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (recA2BRand n k) (recA2BBody n k)

end Masking.PINIConv
