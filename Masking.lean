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
public import Masking.Circuit.Execution

public import Masking.Security.Gadget
public import Masking.Security.Encoding
public import Masking.Security.Simulatable
public import Masking.Security.Notions
public import Masking.Security.Relations
public import Masking.Security.Composition
public import Masking.Security.LooseNIBridge
public import Masking.Security.LeastSetBridge

public import Masking.Security.Folklore.XorSum
public import Masking.Security.Folklore.Intersection
public import Masking.Security.Folklore.LooseNI
public import Masking.Security.Folklore.Order
public import Masking.Security.Folklore.Separations
public import Masking.Security.Folklore.FanOut
public import Masking.Security.Folklore.FanOutInstances

public import Masking.Security.MixedPINI.Defs
public import Masking.Security.MixedPINI.Composition
public import Masking.Security.MixedPINI.Decoded
public import Masking.Security.MixedPINI.BCZCore
public import Masking.Security.MixedPINI.Conversions
public import Masking.Security.MixedPINI.Randomness
public import Masking.Security.MixedPINI.OneRand

public import Masking.Composition.Network
public import Masking.Composition.Correctness
public import Masking.Composition.PINI
public import Masking.Composition.RefreshMul
public import Masking.Composition.NI
public import Masking.Composition.CircuitCell
public import Masking.Composition.Instances
public import Masking.Composition.Counterexamples

public import Masking.Complexity.Measures
public import Masking.Complexity.Asymptotics
public import Masking.Complexity.Recurrence
public import Masking.Complexity.LowerBound

public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult
public import Masking.Gadgets.Goubin
public import Masking.Gadgets.BCZSimulation
public import Masking.Gadgets.HighOrderB2A

public import Masking.Gadgets.Coron17.Program
public import Masking.Gadgets.Coron17.Values
public import Masking.Gadgets.Coron17.Refresh
public import Masking.Gadgets.Coron17.Grouping
public import Masking.Gadgets.Coron17.TwoShares
public import Masking.Gadgets.Coron17.Execution
public import Masking.Gadgets.Coron17.Coupling
public import Masking.Gadgets.Coron17.Simulation
public import Masking.Gadgets.Coron17.Uniform
public import Masking.Gadgets.Coron17.HighOrder

public import Masking.Gadgets.CGV14.Program
public import Masking.Gadgets.CGV14.Ripple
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
public import Masking.Gadgets.KoggeStone.Build
public import Masking.Gadgets.KoggeStone.Circuit
public import Masking.Gadgets.KoggeStone.Blocks
public import Masking.Gadgets.KoggeStone.NonInterference
public import Masking.Gadgets.KoggeStone.OutputSharing
public import Masking.Gadgets.KoggeStone.A2B

public import Masking.Gadgets.TableA2B.Signature
public import Masking.Gadgets.TableA2B.Circuit
public import Masking.Gadgets.TableA2B.Cost
public import Masking.Gadgets.TableA2B.Arith
public import Masking.Gadgets.TableA2B.Exec
public import Masking.Gadgets.TableA2B.Safe
public import Masking.Gadgets.TableA2B.Steps
public import Masking.Gadgets.TableA2B.CoronTchulkine
public import Masking.Gadgets.TableA2B.Debraize
public import Masking.Gadgets.TableA2B.DebraizeCorrect

public import Masking.Gadgets.ModQ.Execution
public import Masking.Gadgets.ModQ.Transfer
public import Masking.Gadgets.ModQ.Words
public import Masking.Gadgets.ModQ.MaskedMatrix
public import Masking.Gadgets.ModQ.Assembly
public import Masking.Gadgets.ModQ.Linear
public import Masking.Gadgets.ModQ.Mult
public import Masking.Gadgets.ModQ.B2AProgram
public import Masking.Gadgets.ModQ.Conversion
public import Masking.Gadgets.ModQ.B2ABit
public import Masking.Gadgets.ModQ.Combine
public import Masking.Gadgets.ModQ.B2A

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
public import Masking.LowerBounds.MultRandomness.SecondOrder

public import Masking.RandomProbing.FailureFunction
public import Masking.RandomProbing.Security
public import Masking.RandomProbing.Composability
public import Masking.RandomProbing.Gadgets
public import Masking.RandomProbing.GoubinWires
public import Masking.RandomProbing.GoubinExact
public import Masking.RandomProbing.GoubinSNIExact

public import Masking.Robust.Notions
public import Masking.Robust.Relations
public import Masking.Robust.Circuit
public import Masking.Robust.Linear
public import Masking.Robust.FirstOrder
public import Masking.Robust.MultDefs
public import Masking.Robust.Mult
public import Masking.Robust.Composition
public import Masking.Robust.And3
public import Masking.Robust.Transition
public import Masking.Robust.ConeTrace
public import Masking.Robust.HPC2Coupling
public import Masking.Robust.HPC2
public import Masking.Robust.WireMap
public import Masking.Robust.And3Flat

public import Masking.Tools.FastCheck.Histogram
public import Masking.Tools.FastCheck.Support
public import Masking.Tools.FastCheck.Checks
public import Masking.Tools.FastCheck.Probing
public import Masking.Tools.FastCheck.Circuit
public import Masking.Tools.FastCheck.Bitwise
public import Masking.Tools.FastCheck.Decide
public import Masking.Tools.FastCheck.Batched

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

public import Masking.Explore.A2BCost.Model
public import Masking.Explore.A2BCost.Induction
public import Masking.Explore.A2BCost.Necessary
public import Masking.Explore.A2BCost.Degree
public import Masking.Explore.A2BCost.Bounds
public import Masking.Explore.A2BCost.Small
public import Masking.Explore.A2BCost.Support
public import Masking.Explore.A2BCost.Three
public import Masking.Explore.A2BCost.Randomness
public import Masking.Explore.A2BCost.Short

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

public import Masking.Explore.Refresh4.Criterion
public import Masking.Explore.Refresh4.Affine
public import Masking.Explore.Refresh4.Rigidity
public import Masking.Explore.Refresh4.Impossible
public import Masking.Explore.Refresh4.Netlist
public import Masking.Explore.Refresh4.MixCriterion
public import Masking.Explore.Refresh4.Four
public import Masking.Explore.Refresh4.Ring
public import Masking.Explore.Refresh4.MulX
public import Masking.Explore.Refresh4.WideWords
public import Masking.Explore.Refresh4.WidthTwo
public import Masking.Explore.Refresh4.Precompute
public import Masking.Explore.Refresh4.Wide
public import Masking.Explore.Refresh4.Main

public import Masking.Explore.Joined
public import Masking.Explore.Joined2
public import Masking.Explore.Joined3
public import Masking.Explore.PINILimits.Parity
public import Masking.Explore.PINILimits.Structure
public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Explore.PINILimits.Tight
public import Masking.Explore.PINILimits.OneBit
public import Masking.Explore.PINILimits.Internal
public import Masking.Explore.PINILimits.Relation
public import Masking.Explore.PINIConv.Seq
public import Masking.Explore.PINIConv.Compose
public import Masking.Explore.PINIConv.LogA2B
public import Masking.Explore.PINIConv.TwoShare
public import Masking.Explore.PINIConv.EvenB2A
public import Masking.Explore.PINIConv.EvenA2B
public import Masking.Explore.PINIConv.Table
public import Masking.Explore.PINIConv.Contracts
public import Masking.Explore.PINIConv.KSProgram
public import Masking.Explore.PINIConv.KSExecution
public import Masking.Explore.PINIConv.KSCost
public import Masking.Explore.PINIConv.KSRound
public import Masking.Explore.PINIConv.KSSecurity
public import Masking.Explore.PINIConv.KSConversion
public import Masking.Explore.PINIConv.KSBounds
public import Masking.Explore.PINIConv.KSComparison
public import Masking.Explore.PINIJoined.Costs
public import Masking.Explore.PINIJoined.EvenMask
public import Masking.Explore.PINIJoined.EvenA2B
public import Masking.Explore.PINIJoined.Adder
public import Masking.Explore.PINIJoined.Simulation
public import Masking.Explore.PINIJoined.Direct
public import Masking.Explore.PINIJoined.Comparison
public import Masking.Explore.PINIJoined.GateBounds
public import Masking.Explore.PINIJoined.CarryAdd
public import Masking.Explore.PINIJoined.CarryProof
public import Masking.Explore.PINIMixed.Typed
public import Masking.Explore.PINIMixed.Sharewise
public import Masking.Explore.PINIMixed.Cells
public import Masking.Explore.PINIMixed.Adder
public import Masking.Explore.PINIMixed.Arx
public import Masking.Explore.PINIMixed.RobustLower
public import Masking.Explore.PINIMixed.Robust
public import Masking.Explore.PINIMixed.Chain
public import Masking.Explore.PINIMixed.Flat
public import Masking.Explore.PINIMixed.Registers
public import Masking.Explore.PINIMixed.RegisteredB2A
public import Masking.Explore.PINIMixed.RegisteredA2B
public import Masking.Explore.PINIMixed.RegisteredSmall
public import Masking.Explore.PINIMixed.RobustNet
public import Masking.Explore.PINIMixed.RegisteredAdder
public import Masking.Explore.PINIMixed.RegisteredArx
public import Masking.Explore.PINIConv.B2AProgram
public import Masking.Explore.PINIConv.B2AExecution
public import Masking.Explore.PINIConv.B2ARecombine
public import Masking.Explore.PINIConv.B2ACoupling
public import Masking.Explore.PINIConv.B2ASecurity
public import Masking.Explore.PINIConv.B2ACost
public import Masking.Explore.PINIConv.B2AComparison
public import Masking.Explore.PINIJoined.Prefix
public import Masking.Explore.PINIJoined.PrefixSimulation
public import Masking.Explore.PINIJoined.PrefixProof
public import Masking.Explore.PINIJoined.PrefixBounds
public import Masking.Explore.PINIJoined.PrefixComparison
public import Masking.Explore.PINIJoined.Compact
public import Masking.Explore.PINIJoined.RowRefresh
public import Masking.Explore.PINIJoined.CompactLoop
public import Masking.Explore.PINIJoined.CompactProof
public import Masking.Explore.PINIJoined.CompactComparison
public import Masking.Explore.PINIJoined.ShortRefresh
public import Masking.Explore.PINIModQ.Program
public import Masking.Explore.PINIModQ.Arithmetic
public import Masking.Explore.PINIModQ.Prefix
public import Masking.Explore.PINIModQ.Selection
public import Masking.Explore.PINIModQ.Reduction
public import Masking.Explore.PINIModQ.Unary
public import Masking.Explore.PINIModQ.Addition
public import Masking.Explore.PINIModQ.Costs
public import Masking.Explore.PINIModQ.Conversion
public import Masking.Explore.PINIModQ.Fold
public import Masking.Explore.PINIModQ.A2B
public import Masking.Explore.PINIModQ.Privacy
public import Masking.Explore.PINIModQ.WordPrivacy
public import Masking.Explore.PINIModQ.ConversionCosts
public import Masking.Explore.PINIModQ.Instances
public import Masking.Explore.PINIModQ.CarryProgram
public import Masking.Explore.PINIModQ.Carry
public import Masking.Explore.PINIModQ.Comparison
public import Masking.Explore.PINIModQ.Tree
public import Masking.Explore.PINIModQ.Expansion
public import Masking.Explore.PINIModQ.TreeMerge
public import Masking.Explore.PINIModQ.RecA2B
public import Masking.Explore.PINIModQ.TreeCost
public import Masking.Explore.PINIModQ.TreeBounds
public import Masking.Explore.PINIModQ.Counting
public import Masking.Explore.PINIModQ.Necessity
public import Masking.Explore.PINIModQ.B2AProgram
public import Masking.Explore.PINIModQ.OutputLaw
public import Masking.Explore.PINIModQ.B2A
public import Masking.Explore.PINIModQ.ResidueTape
public import Masking.Explore.PINIModQ.RoundTrips
public import Masking.Explore.PINIModQ.Levels
public import Masking.Explore.PINIModQ.Factors
public import Masking.Explore.PINIModQ.Width
public import Masking.Explore.PINIModQ.FoldWidth
public import Masking.Explore.PINIModQ.RegisterIndex
public import Masking.Explore.PINIModQ.RegisteredAdd
public import Masking.Explore.PINIModQ.RegisteredCosts
public import Masking.Explore.PINIModQ.RegisteredTree
public import Masking.Explore.PINIModQ.RegisteredA2B
public import Masking.Explore.PINIModQ.RegisteredComparison
public import Masking.Explore.PINIModQ.ChangeNecessary
public import Masking.Explore.PINIModQ.Stable
public import Masking.Explore.PINIModQ.Lookup
public import Masking.Explore.PINIModQ.ChangeSufficient
public import Masking.Explore.PINIModQ.Change
public import Masking.Explore.PINIModQ.ToWord
public import Masking.Explore.PINIModQ.IntervalMerge
public import Masking.Explore.PINIModQ.IntervalTree
public import Masking.Explore.PINIModQ.RobustRecA2B
public import Masking.Explore.PINIModQ.IntervalCosts
public import Masking.Explore.PINIModQ.IntervalComparison
public import Masking.Explore.PINIModQ.Parity
public import Masking.Explore.PINIModQ.OneWord
public import Masking.Explore.PINIModQ.Minimum
public import Masking.Explore.PINIModQ.OutputFit
public import Masking.Explore.PINIModQ.TreeValue
public import Masking.Explore.PINIModQ.TreeWidth
public import Masking.Explore.PINIModQ.RegisteredWord
public import Masking.Explore.PINIModQ.Threshold
public import Masking.Explore.PINIModQ.BitProgram
public import Masking.Explore.PINIModQ.BitTransfer
public import Masking.Explore.PINIModQ.Decode
public import Masking.Explore.PINIModQ.DecodeCosts
public import Masking.Explore.PINIModQ.RegisteredBit
public import Masking.Explore.PINIModQ.RegisteredDecode
public import Masking.Explore.PINIModQ.RegisteredDecodeCosts
public import Masking.Explore.PINIModQ.Order
public import Masking.Explore.PINIModQ.BlockLaw
public import Masking.Explore.PINIModQ.BlockBounds
public import Masking.Explore.PINIModQ.Trit
public import Masking.Explore.PINIModQ.Rail
public import Masking.Explore.PINIModQ.RailProgram
public import Masking.Explore.PINIModQ.RailSums
public import Masking.Explore.PINIModQ.RailMux
public import Masking.Explore.PINIModQ.Linear
public import Masking.Explore.PINIModQ.FullChoice
public import Masking.Explore.PINIModQ.FullRails
public import Masking.Explore.PINIModQ.FullProgram
public import Masking.Explore.PINIModQ.Small
public import Masking.Explore.PINILimits.Gates
public import Masking.Explore.PINILimits.TwoBits
public import Masking.Explore.PINILimits.ThreeBits
public import Masking.Explore.PINILimits.Parallel
public import Masking.Explore.PINILimits.Four
public import Masking.Explore.PINILimits.Late
public import Masking.Explore.PINILimits.Layers
public import Masking.Explore.PINILimits.Cells
public import Masking.Explore.PINILimits.Cycle
public import Masking.Explore.PINILimits.Carry
public import Masking.Explore.PINILimits.CarryProof
public import Masking.Explore.PINILimits.Condition
public import Masking.Explore.PINILimits.Refresh
public import Masking.Explore.PINILimits.Rows
public import Masking.Explore.PINILimits.Words
public import Masking.Explore.PINILimits.Fourth
public import Masking.Explore.PINILimits.Eight
public import Masking.Explore.PINILimits.PairLaw
public import Masking.Explore.PINILimits.Binary
public import Masking.Explore.PINILimits.Twelve
public import Masking.Explore.PINILimits.Minima
public import Masking.Explore.PINILimits.SmallUpper
public import Masking.Explore.PINILimits.Blocks
public import Masking.Explore.PINILimits.Overflow
public import Masking.Explore.PINILimits.Packing
public import Masking.Explore.PINILimits.OverflowCells
public import Masking.Explore.PINILimits.OverflowModel
public import Masking.Explore.PINILimits.OverflowTrace
public import Masking.Explore.PINILimits.OverflowSum
public import Masking.Explore.PINILimits.OverflowProof
public import Masking.Explore.PINILimits.Lanes
public import Masking.Explore.PINILimits.MaskTable
public import Masking.Explore.PINILimits.MaskChecks
public import Masking.Explore.PINILimits.MaskProof
public import Masking.Explore.PINILimits.MaskCircuit
public import Masking.Explore.PINILimits.Seven
public import Masking.Explore.PINILimits.SixChecks
public import Masking.Explore.PINILimits.SixA
public import Masking.Explore.PINILimits.Six
public import Masking.Explore.PINILimits.Uses
public import Masking.Explore.PINILimits.SingleUse
public import Masking.Explore.PINILimits.ParityFlow
public import Masking.Explore.PINILimits.Cancellation
public import Masking.Explore.PINILimits.Diagonal
public import Masking.Explore.PINILimits.LowTrace
public import Masking.Explore.PINILimits.LowBasis
public import Masking.Explore.PINILimits.ShiftSeed
public import Masking.Explore.PINILimits.PortCount
public import Masking.Explore.PINILimits.Connected
public import Masking.Explore.PINILimits.ShareGates
public import Masking.Explore.PINILimits.PrefixGates
public import Masking.Explore.PINILimits.GateIntervals
public import Masking.Explore.PINILimits.GateRatios
public import Masking.Explore.PINILimits.OneCount
public import Masking.Explore.PINILimits.RowCount
public import Masking.Explore.PINILimits.FifthCarry
public import Masking.Explore.PINILimits.TailCounts
public import Masking.Explore.PINILimits.Thirteen
public import Masking.Explore.PINILimits.TwentyThree
public import Masking.Explore.PINILimits.GateTransfer
public import Masking.Explore.PINILimits.SeparateArithmetic
public import Masking.Explore.PINILimits.ThirteenRows
public import Masking.Explore.PINILimits.Joint
public import Masking.Explore.PINILimits.Columns
public import Masking.Explore.PINILimits.PrefixTape
public import Masking.Explore.PINILimits.DirectWords
public import Masking.Explore.PINILimits.Triangular
public import Masking.Explore.PINIMixed.Joined
public import Masking.Explore.PINIMixed.DirectRounds
public import Masking.Explore.PINIMixed.TwoCosts
public import Masking.Explore.PINIMixed.PrefixCosts
public import Masking.Explore.PINIMixed.Sums
public import Masking.Explore.PINIMixed.SumCosts
public import Masking.Explore.PINIMixed.BitCoupling
public import Masking.Explore.PINIMixed.BitRegisters
public import Masking.Explore.PINIConv.RecProgram
public import Masking.Explore.PINIConv.RecCall
public import Masking.Explore.PINIConv.RecExpand
public import Masking.Explore.PINIConv.RecMerge
public import Masking.Explore.PINIConv.RecA2B
public import Masking.Explore.PINIConv.RecCost
public import Masking.Explore.PINIConv.RecBounds
public import Masking.Explore.PINIConv.RecB2AProgram
public import Masking.Explore.PINIConv.RecMasks
public import Masking.Explore.PINIConv.RecRecombine
public import Masking.Explore.PINIConv.RecB2A
public import Masking.Explore.PINIConv.RecB2ACost
public import Masking.Explore.PINIConv.RecChain
public import Masking.Explore.PINIConv.RecWidth
public import Masking.Explore.PINIConv.RecGrowth
public import Masking.Explore.PINIConv.RefreshProgram
public import Masking.Explore.PINIConv.RefreshLoop
public import Masking.Explore.PINIConv.RefreshAdd
public import Masking.Explore.PINIConv.RefreshConversions
public import Masking.Explore.PINIConv.RecSampling
public import Masking.Explore.PINIConv.DirectProgram
public import Masking.Explore.PINIConv.DirectTransfer
public import Masking.Explore.PINIConv.DirectMerge
public import Masking.Explore.PINIConv.DirectA2B
public import Masking.Explore.PINIConv.SplitSums
public import Masking.Explore.PINIConv.DirectCost
public import Masking.Explore.PINIConv.DirectBounds
public import Masking.Explore.PINIConv.SparseProgram
public import Masking.Explore.PINIConv.SparseXor
public import Masking.Explore.PINIConv.SparseA2B
public import Masking.Explore.PINIConv.DirectB2AProgram
public import Masking.Explore.PINIConv.FoldCoupling
public import Masking.Explore.PINIConv.DirectFold
public import Masking.Explore.PINIConv.DirectMasks
public import Masking.Explore.PINIConv.DirectB2A
public import Masking.Explore.PINIConv.DirectB2ACost
public import Masking.Explore.PINIConv.Price
public import Masking.Explore.PINIConv.PriceLimits
public import Masking.Explore.PINIConv.ExactDepth
public import Masking.Explore.PINIConv.DirectOutput
public import Masking.Explore.PINIConv.DirectPrice
public import Masking.Explore.PINIConv.DepthTrace
public import Masking.Explore.PINIConv.DepthRows
public import Masking.Explore.PINIConv.DepthISW
public import Masking.Explore.PINIConv.DepthCall
public import Masking.Explore.PINIConv.DepthRefresh
public import Masking.Explore.PINIConv.DepthPrefix
public import Masking.Explore.PINIConv.DepthTree
public import Masking.Explore.PINIConv.DepthMasks
public import Masking.Explore.PINIConv.DepthGrowth
public import Masking.Explore.PINIConv.RegisterErasure
public import Masking.Explore.PINIConv.WordSaving
public import Masking.Explore.PINIConv.Balanced
public import Masking.Explore.PINIConv.SplitMinima
public import Masking.Explore.PINIConv.Family
public import Masking.Explore.PINIConv.JointTransfer
public import Masking.Explore.PINIConv.Joint
public import Masking.Explore.PINIConv.StrongPair
public import Masking.Explore.PINIConv.StrongLimit
public import Masking.Explore.PINIConv.CrossWire
public import Masking.Explore.PINIConv.StrongCore
public import Masking.Explore.PINIConv.DirectLimit
public import Masking.Explore.PINIConv.StrongCosts
public import Masking.Explore.PINIConv.PairB2A
public import Masking.Explore.PINIConv.MaskTree
public import Masking.Explore.PINIConv.MaskLift
public import Masking.Explore.PINIConv.MaskPrice
public import Masking.Explore.PINIConv.UnitTrace
public import Masking.Explore.PINIConv.UnitRows
public import Masking.Explore.PINIConv.UnitProduct
public import Masking.Explore.PINIConv.UnitPrefix
public import Masking.Explore.PINIConv.UnitCall
public import Masking.Explore.PINIConv.UnitTree
public import Masking.Explore.PINIConv.UnitLimit
public import Masking.Explore.PINIConv.UnitRefresh
public import Masking.Explore.PINIConv.UnitOriginal
public import Masking.Explore.PINIConv.UnitFold
public import Masking.Explore.PINIConv.UnitMasks
public import Masking.Explore.PINIConv.UnitPair
public import Masking.Explore.PINIConv.FoldTree
public import Masking.Explore.PINIConv.FoldRows
public import Masking.Explore.PINIConv.FoldStrong
public import Masking.Explore.PINIConv.FoldDepth
public import Masking.Explore.PINIConv.RoundTape
public import Masking.Explore.PINIConv.FixedWires
public import Masking.Explore.PINIConv.FixedCore
public import Masking.Explore.PINIConv.PrefixGrid
public import Masking.Explore.PINIConv.PrefixCalls
public import Masking.Explore.PINIConv.PrefixNode
public import Masking.Explore.PINIConv.PrefixDomain
public import Masking.Explore.PINIConv.PairParity
public import Masking.Explore.PINIConv.PinHeight
public import Masking.Explore.PINIConv.PinRows
public import Masking.Explore.PINIConv.PinProduct
public import Masking.Explore.PINIConv.PinStage
public import Masking.Explore.PINIConv.PinLocal
public import Masking.Explore.PINIConv.PinMerge
public import Masking.Explore.PINIConv.PinTree
public import Masking.Explore.PINIConv.PinGrowth
public import Masking.Explore.PINIConv.TreeOrders
public import Masking.Explore.PINIJoined.JoinedGates
public import Masking.Explore.PINIJoined.PrefixCells
public import Masking.Explore.PINIJoined.TwoWidths
public import Masking.Explore.PINIJoined.ConversionCosts
public import Masking.Explore.PINIJoined.SumWidths
public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINIJoined.PathGrowth
public import Masking.Explore.PINIJoined.FixedLength
public import Masking.Explore.PINIJoined.Pareto
public import Masking.Explore.PINIJoined.TwoBitPath
public import Masking.Explore.PINIJoined.Layout
public import Masking.Explore.PINIJoined.Realized
public import Masking.Explore.PINIJoined.Combined
public import Masking.Explore.PINIJoined.GateCandidates
public import Masking.Explore.PINIJoined.StrongGates
public import Masking.Explore.PINIJoined.GeneralPaths
public import Masking.Explore.PINIJoined.GeneralWidths
public import Masking.Explore.PINIJoined.RegisteredPaths
public import Masking.Explore.PINIJoined.RegisterCounts
public import Masking.Explore.PINIJoined.RegisterLimits
public import Masking.Explore.PINIJoined.Modulus
public import Masking.Explore.PINIJoined.SmallGates
public import Masking.Explore.PINIJoined.ArithmeticClass
public import Masking.Explore.PINIJoined.TapeBounds
public import Masking.Explore.PINIJoined.TapeLimits
public import Masking.Explore.PINIJoined.PairPaths
public import Masking.Explore.PINIJoined.IntervalPaths
public import Masking.Explore.PINIJoined.CompiledPaths
public import Masking.Explore.PINIJoined.PathInstances
public import Masking.Explore.PINIJoined.StageRows
public import Masking.Explore.PINIMixed.Pipeline
public import Masking.Explore.PINIMixed.Stage
public import Masking.Explore.PINIMixed.WordCoupling
public import Masking.Explore.PINIMixed.WordHPC
public import Masking.Explore.PINIMixed.StageComposition
public import Masking.Explore.PINIMixed.StageOps
public import Masking.Explore.PINIMixed.RobustPrefix
public import Masking.Explore.PINIMixed.RegisteredCosts
public import Masking.Explore.PINIMixed.ArithmeticTree
public import Masking.Explore.PINIMixed.TreeConversion
public import Masking.Explore.PINIMixed.RegisteredRefresh
public import Masking.Explore.PINIMixed.MaskedSum
public import Masking.Explore.PINIMixed.MaskedCircuit
public import Masking.Explore.PINIMixed.BooleanTree
public import Masking.Explore.PINIMixed.TableSelect
public import Masking.Explore.PINIMixed.TableRandom
public import Masking.Explore.PINIMixed.TableDepth
public import Masking.Explore.PINIMixed.Latency
public import Masking.Explore.PINIMixed.TwoRegisters
public import Masking.Explore.PINIMixed.RegisterPair
public import Masking.Explore.PINIMixed.RegisterMin
public import Masking.Explore.PINIMixed.Adjacent
public import Masking.Explore.PINIMixed.OffDiagonal
public import Masking.Explore.PINIMixed.DisjointMerge
public import Masking.Explore.PINIMixed.IntervalTree
public import Masking.Explore.PINIMixed.IndexedMarks
public import Masking.Explore.PINIMixed.RobustRecA2B
public import Masking.Explore.PINIMixed.IntervalCosts
public import Masking.Explore.PINIMixed.IntervalBounds
public import Masking.Explore.PINIMixed.IntervalComparison
public import Masking.Explore.PINIMixed.RobustRecB2A
public import Masking.Explore.PINIMixed.IntervalMaskBounds
public import Masking.Explore.PINIMixed.FourMessage
public import Masking.Explore.PINIMixed.MessageBound
public import Masking.Explore.PINIMixed.AddressBound
public import Masking.Explore.PINIMixed.JointMin
public import Masking.Explore.PINIMixed.IntervalDirect
public import Masking.Explore.PINIMixed.MaskDirect
public import Masking.Explore.PINIMixed.ShareRatios
public import Masking.Explore.PINIMixed.WidthRatios
public import Masking.Explore.PINIMixed.StageFacts
public import Masking.Explore.PINIMixed.CarrySave
public import Masking.Explore.PINIMixed.CarryMerge
public import Masking.Explore.PINIMixed.CarryTree
public import Masking.Explore.PINIMixed.RobustCsaA2B
public import Masking.Explore.PINIMixed.CarryBounds
public import Masking.Explore.PINIMixed.CarryComparison
public import Masking.Explore.PINIMixed.RobustCsaB2A
public import Masking.Explore.PINIMixed.CarryMaskBounds
public import Masking.Explore.PINIMixed.CarryMaskComparison
public import Masking.Explore.PINIMixed.RegisterCover
public import Masking.Explore.PINIMixed.RegisterLower
public import Masking.Explore.PINIMixed.RegisterWords
public import Masking.Explore.PINIMixed.PairViews
public import Masking.Explore.PINIMixed.PairStage
public import Masking.Explore.PINIMixed.JointThree
public import Masking.Explore.PINIMixed.MessageOrder
public import Masking.Explore.PINIMixed.SumRows
public import Masking.Explore.PINIMixed.RobustCsaSum
public import Masking.Explore.PINIMixed.SumBounds
public import Masking.Explore.PINIMixed.SumComparison
public import Masking.Explore.PINIMixed.SumPaths
public import Masking.Explore.PINIMixed.SumPathCosts
public import Masking.Explore.PINIMixed.ArithmeticTotal
public import Masking.Explore.PINIMixed.OneLayerProduct
public import Masking.Explore.PINIMixed.OneLayerViews
public import Masking.Explore.PINIMixed.OneLayerLookup
public import Masking.Explore.PINIMixed.OneLayerSend
public import Masking.Explore.PINIMixed.OneLayerStage
public import Masking.Explore.PINIMixed.OneLayerTable
public import Masking.Explore.PINIMixed.OneLayerConversion
public import Masking.Explore.PINIMixed.OneLayerPrice
public import Masking.Explore.PINIMixed.CyclicRows
public import Masking.Explore.PINIMixed.CyclicThree
public import Masking.Explore.PINIMixed.PrefixRegisters
public import Masking.Explore.PINIMixed.PermutationAddress
public import Masking.Explore.PINIMixed.ErasedCsa
public import Masking.Explore.PINIMixed.ErasedWords
public import Masking.Explore.PINIMixed.ErasedGates
public import Masking.Explore.PINIMixed.SumBaselines

/-!
# Masking

A Lean 4 framework for masked circuits in the probing model.

The library has eleven layers.

* `Masking.Foundations`: counting semantics for uniform randomness, XOR-affine functions,
  carry chains and borrow chains.
* `Masking.Circuit`: gate bases, a builder for straight-line programs, masked circuits.
  The circuit model is the model of CSLib.
* `Masking.Security`: gadgets, encodings, perfect simulation, the security notions
  (probing security, NI, SNI, PINI), their relations, the composition theorems.
  * `Masking.Security.Folklore` covers simulation sets, loose NI and fan-out.
  * `Masking.Security.MixedPINI` covers different input and output domains and conversions.
* `Masking.Composition` proves correctness and security for networks of gadgets.
* `Masking.Complexity`: cost measures (time, space, randomness), asymptotic cost, cost
  recurrences, vocabulary for lower bounds.
* `Masking.Gadgets`: known gadgets and the theorems of known work.
  * `Masking.Gadgets.Coron17` converts Boolean shares to arithmetic shares.
  * `Masking.Gadgets.CGV14` converts arithmetic shares with a ripple adder.
  * `Masking.Gadgets.KoggeStone` uses a parallel prefix adder for two shares.
  * `Masking.Gadgets.TableA2B` uses tables for arithmetic to Boolean conversion.
  * `Masking.Gadgets.ModQ` covers arithmetic and conversion modulo a positive integer.
* `Masking.LowerBounds` gives bounds on randomness and gate counts.
  * `Masking.LowerBounds.Refresh` covers refresh gadgets.
  * `Masking.LowerBounds.AndCount` covers addition and conversions.
  * `Masking.LowerBounds.MultRandomness` covers multiplication gadgets.
* `Masking.RandomProbing` studies failure probabilities and composition.
* `Masking.Robust` models glitch-extended probes, registers and composition.
* `Masking.Tools.FastCheck` gives verified decisions for the four standard security notions.
* `Masking.Explore` studies conversions, refresh circuits and their costs.
  * `Masking.Explore.RandomFreeB2A` gives bit and word circuits with no fresh randomness.
  * `Masking.Explore.A2BCost` bounds the minimum gate count for two-share A2B on words.
  * `Masking.Explore.A2BCostAlt` compares parallel and serial A2B circuits and restricted costs.
  * `Masking.Explore.RandomFreeB2AAlt` characterizes reachable functions.
  * `Masking.Explore.New` studies output distributions and conversions with one random word.
  * `Masking.Explore.Refresh4` studies the randomness of four-share Boolean refresh circuits.
-/
