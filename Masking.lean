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
public import Masking.Security.Folklore.XorSum
public import Masking.Security.Folklore.Intersection
public import Masking.Security.Folklore.LooseNI
public import Masking.Security.Folklore.Order
public import Masking.Security.Folklore.Separations
public import Masking.Security.Folklore.FanOut
public import Masking.Security.Folklore.FanOutInstances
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
public import Masking.LowerBounds.Refresh.Uniformity
public import Masking.LowerBounds.Refresh.Randomness
public import Masking.LowerBounds.Refresh.FixedProgram
public import Masking.LowerBounds.Refresh.ThreeShares
public import Masking.LowerBounds.Refresh.LowOrder
public import Masking.LowerBounds.AndCount.Degree
public import Masking.LowerBounds.AndCount.Addition
public import Masking.LowerBounds.AndCount.Synthesis
public import Masking.LowerBounds.AndCount.Transfer
public import Masking.LowerBounds.AndCount.Words
public import Masking.LowerBounds.AndCount.Conversion
public import Masking.LowerBounds.AndCount.TrivialB2A
public import Masking.LowerBounds.MultRandomness.Condition
public import Masking.LowerBounds.MultRandomness.Proposition
public import Masking.LowerBounds.MultRandomness.Linear
public import Masking.LowerBounds.MultRandomness.Comparison
public import Masking.LowerBounds.MultRandomness.FirstOrder
public import Masking.Composition.Network
public import Masking.Composition.PINI
public import Masking.Composition.RefreshMul
public import Masking.Composition.NI
public import Masking.Composition.CircuitCell
public import Masking.Composition.Instances
public import Masking.Composition.Counterexamples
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
public import Masking.Security.MixedPINI.Defs
public import Masking.Security.MixedPINI.Composition
public import Masking.Security.MixedPINI.Decoded
public import Masking.Security.MixedPINI.BCZCore
public import Masking.Security.MixedPINI.Conversions
public import Masking.Security.MixedPINI.OneRand
public import Masking.Gadgets.Coron17.Program
public import Masking.Gadgets.Coron17.Values
public import Masking.Gadgets.Coron17.Refresh
public import Masking.Gadgets.Coron17.Grouping
public import Masking.Gadgets.Coron17.TwoShares
public import Masking.Gadgets.Coron17.Execution
public import Masking.Gadgets.Coron17.Coupling
public import Masking.Gadgets.Coron17.Simulation
public import Masking.Gadgets.Coron17.HighOrder
public import Masking.Gadgets.CGV14.Program
public import Masking.Gadgets.CGV14.Mult
public import Masking.Gadgets.CGV14.Execution
public import Masking.Gadgets.CGV14.Transfer
public import Masking.Gadgets.CGV14.Simulation
public import Masking.Gadgets.CGV14.Composition
public import Masking.Gadgets.CGV14.Circuit
public import Masking.Gadgets.CGV14.Conversion
public import Masking.Gadgets.CGV14.NotSNI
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
public import Masking.Gadgets.ModQ.Execution
public import Masking.Gadgets.ModQ.Transfer
public import Masking.Gadgets.ModQ.MaskedMatrix
public import Masking.Gadgets.ModQ.Assembly
public import Masking.Gadgets.ModQ.Linear
public import Masking.Gadgets.ModQ.Mult
public import Masking.Gadgets.ModQ.B2AProgram
public import Masking.Gadgets.ModQ.Conversion
public import Masking.Gadgets.ModQ.B2ABit
public import Masking.Gadgets.ModQ.B2A
public import Masking.RandomProbing.FailureFunction
public import Masking.RandomProbing.Security
public import Masking.RandomProbing.Composability
public import Masking.RandomProbing.Gadgets
public import Masking.RandomProbing.GoubinWires
public import Masking.RandomProbing.GoubinExact
public import Masking.RandomProbing.GoubinSNIExact
public import Masking.Explore.A2BCostAlt.Circuit
public import Masking.Explore.A2BCostAlt.Carry
public import Masking.Explore.A2BCostAlt.Wire
public import Masking.Explore.A2BCostAlt.Execution
public import Masking.Explore.A2BCostAlt.Bounds
public import Masking.Explore.A2BCostAlt.Structure
public import Masking.Explore.A2BCostAlt.Support
public import Masking.Explore.A2BCostAlt.Variants
public import Masking.Explore.A2BCostAlt.Serial
public import Masking.Explore.A2BCostAlt.SerialBits
public import Masking.Explore.A2BCostAlt.SerialProof
public import Masking.Explore.A2BCostAlt.Table
public import Masking.Explore.RandomFreeB2AAlt.Walsh
public import Masking.Explore.RandomFreeB2AAlt.Reach
public import Masking.Explore.RandomFreeB2AAlt.Conversion
public import Masking.Explore.RandomFreeB2AAlt.Word
public import Masking.Explore.RandomFreeB2AAlt.Completeness
public import Masking.Explore.New.Trace
public import Masking.Explore.New.OneWord
public import Masking.Explore.New.OutputLaw
public import Masking.Explore.New.Randomness
public import Masking.Explore.New.Conversions
public import Masking.Explore.New.Reduction
public import Masking.Explore.New.ShortMask
public import Masking.Explore.New.Reuse
public import Masking.Explore.New.Rounds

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
