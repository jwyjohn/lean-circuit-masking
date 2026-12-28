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

import MaskingTest.Review.X1.Circuits
import MaskingTest.Review.X1.Costs
import MaskingTest.Review.X1.Decisions
import MaskingTest.Review.X1.Semantics
import MaskingTest.Review.X1.Trust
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
* `MaskingTest.Explore` checks costs, output laws and searches on small circuits.
* `MaskingTest.Review` checks the circuit model, trust policy and security definitions.
* `MaskingTest.Slow` contains the longer checks for refresh and multiplication.
* `lake build MaskingTest.Slow2` runs the separate group of tests that took about a minute
  or more each. It includes `MaskingTest.Slow`, the longer searches, the minimum gate count
  proofs and random probing checks.
-/
