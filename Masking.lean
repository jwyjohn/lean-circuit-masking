/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Count
public import Masking.Foundations.XorAffine
public import Masking.Foundations.Borrow
public import Masking.Circuit.Basis
public import Masking.Circuit.Builder
public import Masking.Circuit.Masked
public import Masking.Security.Gadget
public import Masking.Security.Encoding
public import Masking.Security.Simulatable
public import Masking.Security.Notions
public import Masking.Security.Relations
public import Masking.Security.Composition
public import Masking.Complexity.Measures
public import Masking.Circuit.Execution
public import Masking.Complexity.Asymptotics
public import Masking.Complexity.Recurrence
public import Masking.Complexity.LowerBound
public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult
public import Masking.Gadgets.Goubin
public import Masking.Gadgets.BCZSimulation
public import Masking.Gadgets.HighOrderB2A
public import Masking.Gadgets.KoggeStone.Carry
public import Masking.Gadgets.KoggeStone.Track
public import Masking.Gadgets.KoggeStone.Circuit
public import Masking.Gadgets.KoggeStone.Blocks
public import Masking.Gadgets.KoggeStone.NonInterference
public import Masking.Gadgets.KoggeStone.A2B
public import Masking.Gadgets.TableA2B.Signature
public import Masking.Gadgets.TableA2B.Circuit
public import Masking.Gadgets.TableA2B.Arith
public import Masking.Gadgets.TableA2B.Exec
public import Masking.Gadgets.TableA2B.Safe
public import Masking.Gadgets.TableA2B.Steps
public import Masking.Gadgets.TableA2B.CoronTchulkine
public import Masking.Gadgets.TableA2B.Debraize
public import Masking.Gadgets.TableA2B.DebraizeCorrect

/-!
# Masking

A Lean 4 framework for masked circuits in the probing model.

The library has five layers:

* `Masking.Foundations`: counting semantics for uniform randomness, XOR-affine functions,
  carry chains and borrow chains.
* `Masking.Circuit`: gate bases, a builder for straight-line programs, masked circuits.
  The circuit model is the model of CSLib.
* `Masking.Security`: gadgets, encodings, perfect simulation, the security notions
  (probing security, NI, SNI, PINI), their relations, the composition theorems.
* `Masking.Complexity`: cost measures (time, space, randomness), asymptotic cost, cost
  recurrences, vocabulary for lower bounds.
* `Masking.Gadgets`: known gadgets and the theorems of known work.
-/
