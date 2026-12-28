/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import MaskingTest.Circuits
import MaskingTest.Security
import MaskingTest.Security.Folklore.Checks
import MaskingTest.Security.Folklore.FanOut
import MaskingTest.Security.MixedPINI.Wires
import MaskingTest.Security.MixedPINI.Conversions
import MaskingTest.Security.MixedPINI.Notion
import MaskingTest.Security.MixedPINI.OneRand

import MaskingTest.Composition.Networks
import MaskingTest.Composition.OrderOne
import MaskingTest.Composition.OrderOneSumNI
import MaskingTest.Composition.OrderOneSumPINI

import MaskingTest.Gadgets.CGV14.Conversion
import MaskingTest.Gadgets.CGV14.OneProbe
import MaskingTest.Gadgets.CGV14.ConversionSecurity
import MaskingTest.Gadgets.CGV14.Security
import MaskingTest.Gadgets.CGV14.Uniform
import MaskingTest.Gadgets.Coron17.Conversion
import MaskingTest.Gadgets.Coron17.Security
import MaskingTest.Gadgets.KoggeStone.Eval
import MaskingTest.Gadgets.ModQ.Checker
import MaskingTest.Gadgets.ModQ.Circuits
import MaskingTest.Gadgets.ModQ.Decide
import MaskingTest.Gadgets.ModQ.Security
import MaskingTest.Gadgets.TableA2B.Eval
import MaskingTest.Gadgets.TableA2B.Instances

import MaskingTest.LowerBounds.AndCount.Checks
import MaskingTest.LowerBounds.MultRandomness.Checks
import MaskingTest.LowerBounds.MultRandomness.ThreeShares
import MaskingTest.LowerBounds.Refresh.Boundary
import MaskingTest.LowerBounds.Refresh.Checks
import MaskingTest.LowerBounds.Refresh.Uniform

import MaskingTest.RandomProbing.Evaluator
import MaskingTest.RandomProbing.Data
import MaskingTest.RandomProbing.DataThree
import MaskingTest.RandomProbing.SNIExact
import MaskingTest.RandomProbing.SlowSNI
import MaskingTest.RandomProbing.SlowSNIFour

import MaskingTest.Robust.Util
import MaskingTest.Robust.Checker
import MaskingTest.Robust.Gadgets

import MaskingTest.Tools.FastCheck.Agreement
import MaskingTest.Tools.FastCheck.Benchmark
import MaskingTest.Tools.FastCheck.Cross
import MaskingTest.Tools.FastCheck.Cross2
import MaskingTest.Tools.FastCheck.Examples
import MaskingTest.Tools.FastCheck.Kernel

import MaskingTest.Explore.A2BCost.Search
import MaskingTest.Explore.A2BCost.Checks
import MaskingTest.Explore.A2BCost.SearchBeam
import MaskingTest.Explore.A2BCost.SearchK4
import MaskingTest.Explore.A2BCostAlt.Checks
import MaskingTest.Explore.A2BCostAlt.Reuse
import MaskingTest.Explore.A2BCostAlt.Serial
import MaskingTest.Explore.New.OneWord
import MaskingTest.Explore.New.OutputLaw
import MaskingTest.Explore.New.Reuse
import MaskingTest.Explore.New.Rounds
import MaskingTest.Explore.New.ShortMask
import MaskingTest.Explore.RandomFreeB2A.Checks
import MaskingTest.Explore.RandomFreeB2A.Search
import MaskingTest.Explore.RandomFreeB2A.SearchSix
import MaskingTest.Explore.RandomFreeB2A.SearchThree
import MaskingTest.Explore.RandomFreeB2AAlt.Selection
import MaskingTest.Explore.RandomFreeB2AAlt.Two
import MaskingTest.Explore.RandomFreeB2AAlt.Word
import MaskingTest.Explore.Refresh4.Checker
import MaskingTest.Explore.Refresh4.Gadgets
import MaskingTest.Explore.Refresh4.Generic
import MaskingTest.Explore.Refresh4.SearchBits

import MaskingTest.Review.X1.Circuits
import MaskingTest.Review.X1.Costs
import MaskingTest.Review.X1.Decisions
import MaskingTest.Review.X1.Semantics
import MaskingTest.Review.X2.Arithmetic
import MaskingTest.Review.X2.Components
import MaskingTest.Review.X2.Conversion
import MaskingTest.Review.X2.Derivations
import MaskingTest.Review.X2.Multiplication
import MaskingTest.Review.X2.Observations
import MaskingTest.Review.X2.PiniProduct
import MaskingTest.Review.X2.Refresh
import MaskingTest.Review.X2.Simulation
import MaskingTest.Review.X2.Support
import MaskingTest.Review.X2.Uniform

/-!
# Checks by evaluation

The files in `MaskingTest` examine the definitions of the library with `#guard`.
The compiler evaluates each check. A check is not a proof in the kernel.
Thus these files are not part of the library `Masking`, and no theorem uses them.

* `MaskingTest.Util` supplies helpers for the circuit checks.
* `MaskingTest.Circuits` checks build flags, gate counts and outputs.
* `MaskingTest.Security` checks security notions on small gadgets, including loose NI and PINI.
* `MaskingTest.Composition` checks networks of gadgets.
* `MaskingTest.Gadgets` checks conversions and arithmetic circuits.
* `MaskingTest.LowerBounds` checks hypotheses and boundary cases.
* `MaskingTest.RandomProbing` checks failure probabilities and coefficients.
* `MaskingTest.Robust` checks extended probes on circuits with and without registers.
* `MaskingTest.Tools.FastCheck` compares decisions and checks examples in the kernel.
  The build compiles the benchmark entry point without running it.
  `MaskingTest.Tools.FastCheck.Cross` checks refresh, conversion and separation examples.
  `MaskingTest.Tools.FastCheck.Cross2` proves one-probe decisions for additive input shares.
* `MaskingTest.Explore` checks costs, output laws and searches on small circuits.
  `MaskingTest.Explore.A2BCost.Search` supplies the search engine for both groups.
  This group includes its checks, the beam search and the short width-four search.
  Its refresh tests compare simulation checks and search for four-share circuits.
* `MaskingTest.Review` checks the circuit model and security definitions.
* `MaskingTest.Slow` contains the longer checks for refresh and multiplication.
* `lake build MaskingTest.Slow2` runs the longer tests and the trust inventory.
  The inventory imports the audit entry point. It must run separately from the benchmark.
-/
