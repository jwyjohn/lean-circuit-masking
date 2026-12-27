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
public import Masking.Explore.RandomFreeB2A.Execution
public import Masking.Explore.RandomFreeB2A.Model
public import Masking.Explore.RandomFreeB2A.BitValues
public import Masking.Explore.RandomFreeB2A.Bit
public import Masking.Explore.RandomFreeB2A.WordValues
public import Masking.Explore.RandomFreeB2A.WordTrace
public import Masking.Explore.RandomFreeB2A.Word
public import Masking.Explore.RandomFreeB2A.WordTwo
public import Masking.Explore.RandomFreeB2A.NonInterference
public import Masking.Explore.RandomFreeB2A.Composition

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
