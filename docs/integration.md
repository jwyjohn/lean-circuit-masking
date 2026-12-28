# Round 1 integration

All counts, timings and file assignments in this part refer to round 1.

## Goal

Build the 17 reviewed directions together on `integration/all`. Check the trust
policy, group the tests by build time and compare the results across directions.
The round covers A1, A2, A3, A4, B1, B4, C1, C2a, C2b, C2c, C4, D, X1, X2,
X3, X4 and X5.

## State of the merged tree

The initial `lake build Masking` passed with 4169 jobs. After the import check,
`lake build Masking MaskingTest audit` passed with 4184 jobs. Both audit commands
examined 3716 declarations. Each reported zero uses of `sorry` and zero uses of
other axioms.

### Results

| Final check | Result |
| --- | --- |
| Library modules | 157 files under `Masking/` and the root `Masking.lean`. Each of the 157 has exactly one direct public import. |
| Test modules | 75 individual modules, the group `MaskingTest.Slow2` and the root `MaskingTest.lean`. |
| `lake build Masking MaskingTest audit` | Build completed successfully (4322 jobs). |
| `lake build MaskingTest.Slow2` | Build completed successfully (4191 jobs). The final run took 521.23 seconds, including 517 seconds for `MaskingTest.Slow`. |
| `lake exe audit` | 3740 declarations examined, 0 with `sorry`, 0 with other axioms. |
| `lake exe audit --sorry` | The same 3740 declarations and zero counts. The command printed no names. |
| `MaskingTest.Review.X1.Trust` | The evaluation checked 8308 constants, including 2870 private definitions and theorems, 1423 other internal details and 275 constants of other kinds. It found zero forbidden axiom dependencies. |

Both audit commands printed `result: the library obeys the trust policy`.
The function `isAudited` in `Audit.lean` selects the declarations.
The X1 evaluation also lists 24 generated
`_sizeOf_inst` instances outside the selection and compiler flags on generated
`ctorIdx._impl` constants. The new Lean modules use the default resource limits.

## Corrections for the merge

Lean accepted all generated names. All public statements of the merged
directions remain unchanged.

| File | Cause | Change |
| --- | --- | --- |
| `Masking.lean` | Ten modules had only indirect imports. The layer list covered five directories. | Group the direct imports by directory. List all nine layers and their subdirectories. |
| `MaskingTest/LowerBounds/MultRandomness/Checks.lean` | Both `Masking.Security.Folklore.LooseNI` (A3) and `Masking.LowerBounds.MultRandomness.Condition` (A4) export a definition called `IsLooseNI`. This test opens both namespaces. | Qualify the guards for `domMul 2` and `sumWire` with `Masking.MultRandomness.IsLooseNI`. |
| `MaskingTest.lean` | Only two direct imports covered the original suite. | Import every short test and describe both groups. |
| `MaskingTest/Slow2.lean` | Some tests take over a minute. | Collect the longer tests in a separate target. Include the unchanged `MaskingTest.Slow`. |
| `Masking/Security/LooseNIBridge.lean` | A3 and A4 use two names for the same proposition. | Prove equivalence at all orders. Add the public import to `Masking.lean`. |
| `Masking/Explore/Joined.lean` | Several results use hypotheses or witnesses from different directions. | Prove the combined cost and output statements below. Add the public import to `Masking.lean`. |

The ten direct imports, relative to `Masking`, are
`Composition.Correctness`, `Gadgets.CGV14.Ripple`, `Gadgets.Coron17.Uniform`,
`Gadgets.KoggeStone.Build`, `Gadgets.KoggeStone.OutputSharing`,
`Gadgets.ModQ.Combine`, `Gadgets.ModQ.Words`, `Gadgets.TableA2B.Cost`,
`LowerBounds.MultRandomness.SecondOrder` and `Security.MixedPINI.Randomness`.
Each of the 155 original modules has exactly one public import.

## Test modules

I ran `/usr/bin/time -p lake build <module>` for one module at a time.
The elapsed time includes Lake startup and dependency checks. Lake reports the
time for a module separately when it builds that module. For each of the 24
cache hits I ran `/usr/bin/time -p lake env lean <file>` separately. The module
time for those rows has a star and includes startup. I used the module time
for the 60 second threshold. Combined build times vary with load. For example,
`Security` took 64 seconds in the final combined build and 33.42 seconds on its
own. `RandomProbing.Checks` took 41 seconds in the final group and 64 seconds
in its individual build. The table uses the prefix `MaskingTest.`
for all module names. The compiler runs the `#guard` and `#eval` checks.
The kernel checks the theorem declarations. No library theorem imports a test.
For example, `Explore.RandomFreeB2AAlt.Minimum` proves `binary_minimum` and
`basic_minimum` with kernel certificates. The searches in
`Explore.RandomFreeB2A.SearchThreeBits` and `Explore.RandomFreeB2A.SearchThreeSix`
are evaluations.

All 75 modules passed. The default target imports 70 directly and `Slow2`
imports five. No test appears in both lists. With the dependencies built,
the default target took 4.51 seconds and the separate target took 2.90 seconds.

| Module | Named build (s) | Module time (s) | Imported by |
| --- | ---: | ---: | --- |
| `Util` | 4.29 | 1.77* | MaskingTest |
| `Circuits` | 3.59 | 2.36* | MaskingTest |
| `Security` | 2.27 | 33.42* | MaskingTest |
| `Composition.Networks` | 8.11 | 4.9 | MaskingTest |
| `Composition.OrderOne` | 5.58 | 1.0 | MaskingTest |
| `Composition.OrderOneSumNI` | 12.87 | 9.3 | MaskingTest |
| `Composition.OrderOneSumPINI` | 14.37 | 11 | MaskingTest |
| `Explore.A2BCostAlt.Checks` | 1.69 | 19.77* | MaskingTest |
| `Explore.A2BCostAlt.Reuse` | 2.83 | 23.77* | MaskingTest |
| `Explore.A2BCostAlt.Serial` | 3.82 | 9.54* | MaskingTest |
| `Explore.New.OneWord` | 1.62 | 3.75* | MaskingTest |
| `Explore.New.OutputLaw` | 2.33 | 8.63* | MaskingTest |
| `Explore.New.Reuse` | 4.08 | 2.86* | MaskingTest |
| `Explore.New.Rounds` | 3.60 | 8.57* | MaskingTest |
| `Explore.New.ShortMask` | 3.34 | 16.99* | MaskingTest |
| `Explore.RandomFreeB2A.Checks` | 2.85 | 1.99* | MaskingTest |
| `Explore.RandomFreeB2A.Search` | 3.07 | 10.20* | MaskingTest |
| `Explore.RandomFreeB2A.SearchSix` | 3.61 | 27.57* | MaskingTest |
| `Explore.RandomFreeB2A.SearchThree` | 2.62 | 17.47* | MaskingTest |
| `Explore.RandomFreeB2A.SearchThreeBits` | 1.50 | 125.36* | Slow2 |
| `Explore.RandomFreeB2A.SearchThreeSix` | 2.88 | 156.15* | Slow2 |
| `Explore.RandomFreeB2AAlt.Minimum` | 3.05 | 62.69* | Slow2 |
| `Explore.RandomFreeB2AAlt.Selection` | 2.30 | 2.53* | MaskingTest |
| `Explore.RandomFreeB2AAlt.Two` | 1.18 | 5.55* | MaskingTest |
| `Explore.RandomFreeB2AAlt.Word` | 1.94 | 2.79* | MaskingTest |
| `Gadgets.CGV14.Conversion` | 4.78 | 1.9 | MaskingTest |
| `Gadgets.CGV14.ConversionSecurity` | 39.12 | 34 | MaskingTest |
| `Gadgets.CGV14.OneProbe` | 5.82 | 3.8 | MaskingTest |
| `Gadgets.CGV14.Security` | 36.44 | 32 | MaskingTest |
| `Gadgets.CGV14.Uniform` | 34.08 | 29 | MaskingTest |
| `Gadgets.Coron17.Conversion` | 8.21 | 3.9 | MaskingTest |
| `Gadgets.Coron17.Security` | 32.41 | 28 | MaskingTest |
| `Gadgets.KoggeStone.Eval` | 3.66 | 1.7 | MaskingTest |
| `Gadgets.ModQ.Checker` | 5.19 | 2.5 | MaskingTest |
| `Gadgets.ModQ.Circuits` | 5.00 | 3.7 | MaskingTest |
| `Gadgets.ModQ.Decide` | 1.13 | 4.48* | MaskingTest |
| `Gadgets.ModQ.Security` | 25.78 | 24 | MaskingTest |
| `Gadgets.TableA2B.Eval` | 3.22 | 3.01* | MaskingTest |
| `Gadgets.TableA2B.Instances` | 4.94 | 1.5 | MaskingTest |
| `LowerBounds.AndCount.Checks` | 9.26 | 7.4 | MaskingTest |
| `LowerBounds.MultRandomness.Checks` | 5.15 | 3.9 | MaskingTest |
| `LowerBounds.MultRandomness.ThreeShares` | 13.70 | 10 | MaskingTest |
| `LowerBounds.Refresh.Boundary` | 5.15 | 1.7 | MaskingTest |
| `LowerBounds.Refresh.Checks` | 9.55 | 7.4 | MaskingTest |
| `LowerBounds.Refresh.Uniform` | 4.20 | 2.7 | MaskingTest |
| `RandomProbing.Checks` | 68.94 | 64 | Slow2 |
| `RandomProbing.Data` | 13.77 | 9.1 | MaskingTest |
| `RandomProbing.DataThree` | 55.61 | 51 | MaskingTest |
| `RandomProbing.Evaluator` | 6.01 | 2.1 | MaskingTest |
| `RandomProbing.SNIExact` | 2.06 | 2.03* | MaskingTest |
| `RandomProbing.SlowSNI` | 9.03 | 4.9 | MaskingTest |
| `RandomProbing.SlowSNIFour` | 50.76 | 46 | MaskingTest |
| `Review.X1.Circuits` | 6.41 | 2.0 | MaskingTest |
| `Review.X1.Costs` | 4.96 | 1.7 | MaskingTest |
| `Review.X1.Decisions` | 6.70 | 3.8 | MaskingTest |
| `Review.X1.Semantics` | 3.53 | 1.8 | MaskingTest |
| `Review.X1.Trust` | 8.32 | 6.6 | MaskingTest |
| `Review.X2.Arithmetic` | 7.71 | 4.4 | MaskingTest |
| `Review.X2.Components` | 6.53 | 2.2 | MaskingTest |
| `Review.X2.Conversion` | 4.30 | 1.8 | MaskingTest |
| `Review.X2.Derivations` | 6.34 | 3.7 | MaskingTest |
| `Review.X2.Multiplication` | 5.16 | 1.7 | MaskingTest |
| `Review.X2.Observations` | 4.73 | 2.4 | MaskingTest |
| `Review.X2.PiniProduct` | 4.74 | 2.2 | MaskingTest |
| `Review.X2.Refresh` | 11.19 | 6.0 | MaskingTest |
| `Review.X2.Simulation` | 4.68 | 2.8 | MaskingTest |
| `Review.X2.Support` | 7.26 | 2.6 | MaskingTest |
| `Review.X2.Uniform` | 5.73 | 2.6 | MaskingTest |
| `Security.Folklore.Checks` | 14.11 | 11 | MaskingTest |
| `Security.Folklore.FanOut` | 11.69 | 7.9 | MaskingTest |
| `Security.MixedPINI.Conversions` | 34.99 | 31 | MaskingTest |
| `Security.MixedPINI.Notion` | 20.08 | 18 | MaskingTest |
| `Security.MixedPINI.OneRand` | 21.85 | 20 | MaskingTest |
| `Security.MixedPINI.Wires` | 5.74 | 2.6 | MaskingTest |
| `Slow` | 510.95 | 509 | Slow2 |
| `Slow2` | 521.23 | 1.8 | Separate target |

## Overlap table

Names in this section are relative to `Masking` unless they start with
`MaskingTest`. A library check is a kernel proof in the merged tree. A scratch
check is a kernel proof in a local file under `.scratch/`. Inspection
means I compared the statements without proving the implication in Lean.

### Boolean to arithmetic conversion

| Directions | Statements | Implication and scope | Check |
| --- | --- | --- | --- |
| B1, X4 | `RandomFreeB2A.wordB2A_isRandomFree`, `RandomFreeB2AAlt.wordCircuit_randCount`, `RandomFreeB2AAlt.wordCircuit_implements`, `RandomFreeB2AAlt.wordCircuit_isProbingSecure` | Both give a witness for `RandomFreeB2A.IsRandomFreeB2A` at every width. Both output lemmas (`RandomFreeB2A.wordB2A_output`, `RandomFreeB2AAlt.wordCircuit_output`) give `(goubinPhi a b, b)`. Equal outputs alone do not transfer probe security. | Library, `Joined.wordCircuit_isRandomFree` and `Joined.randomFree_output_eq` |
| B1, X4 | `RandomFreeB2A.wordB2A_size`, `RandomFreeB2A.wordB2ATwo_size`, `RandomFreeB2AAlt.wordCircuit_size` | Neither count implies the other. B1 uses 20 gates at every width and has a separate six-gate program at width two. X4 uses one at width zero and `2 + 15*(k-1)` otherwise. | Inspection of sizes. Scratch for equality of both shares at width two via `RandomFreeB2A.wordB2ATwo_output`. |
| B1, X4 | `RandomFreeB2A.not_isNI_of_subsingleton`, `RandomFreeB2AAlt.wordCircuit_randCount`, `RandomFreeB2AAlt.wordCircuit_implements` | The B1 theorem rules out 1-NI for the X4 program at every width of at least two. This instance alone gives no general impossibility theorem. | Scratch |
| B1, X4, A2 | `RandomFreeB2A.bitB2A_isRandomFree`, `RandomFreeB2A.bitB2A_size`, `RandomFreeB2A.bitB2A_andCount`, `RandomFreeB2AAlt.conversion`, `RandomFreeB2AAlt.conversion_iff_valid`, `RandomFreeB2AAlt.ValidPair.exists_wordCircuit`, `one_le_andCount_of_b2a` | X4 characterizes reachable pairs and gives word witnesses. This does not imply B1's bit cost of `6*(k-1)-1` gates and `2*(k-1)` ANDs. At width two B1 uses five gates. The bounds for `RandomFreeB2AAlt.Two.Fits` in `MaskingTest.RandomFreeB2AAlt.Minimum.basic_minimum` and `MaskingTest.RandomFreeB2AAlt.Minimum.binary_minimum` are five and four. A2 needs packed bit ports, positive input share count, at most five output shares, width at least two and one-probe security. It bounds AND gates only. | Inspection of the models. The X4 minima are kernel proofs. |
| B4, X5 | `goubinB2AOneRand_size`, `goubinB2AOneRand_randCount`, `goubinB2AOneRand_implements`, `goubinB2AOneRand_isSNI`, `goubinB2AOneRand_output`, `oneWordB2A_size`, `oneWordB2A_randCount`, `oneWordB2A_implements`, `oneWordB2A_isSNI`, `oneWordB2A_output` | Each gives seven gates, one random word and 1-SNI. Neither establishes security of the other program. The first XOR reads inputs 0 and 2 in B4 and 1 and 2 in X5. The programs differ for every width. For input shares `a,b`, B4 with coin `γ` has the same output pair as X5 with coin `b XOR γ`. | Library, `Joined.oneRand_program_ne` and `Joined.oneRand_output_eq` |
| B4, X5 | `MixedPINI.card_pow_dvd_card_of_isSNI`, `MixedPINI.two_pow_dvd_card_of_isSNI_b2a`, `IsSNI.b2a_dvd_card`, `exists_b2a_isSNI_iff` | The general divisibility theorem specializes to B2A. With `m+1` input shares, `n+1` output shares and order `n`, `(2^k)^n` divides the number of coins. B4 implies the X5 necessity result even without inhabited coins. For two shares and inhabited finite coins, X5 also constructs a gadget from divisibility. Necessity alone gives no construction. | Scratch for B4 to X5. X5 proves sufficiency in the library. |
| A1, B4, X5 | `MaskedCircuit.le_randCount_of_isSNI_of_surjective`, `MaskedCircuit.le_randCount_of_b2a`, `MixedPINI.le_randCount_of_isSNI_b2a`, `b2a_sni_randCount_le` | At positive width B4 implies the X5 circuit bound and the equal-share B2A case in A1. X5 assumes well-formedness. B4 permits different input and output share counts. A1 also treats other bases and surjective functions. | Scratch for B4 to X5 and B4 to A1, with the trivial zero-share case handled separately |
| B1, B4, X5 | `RandomFreeB2A.one_le_niComplexity_randCount`, `niComplexity_le_sniComplexity`, `goubinB2AOneRand_isSNI`, `b2a_sni_randCount_eq_one` | At width at least two the B1 lower bound for NI implies the SNI lower bound. Either one-word SNI witness bounds both minima from above. An SNI lower bound alone does not bound NI from below. X5 also covers width one for SNI. | Library, see Joined theorems |
| B1, B4 | `RandomFreeB2A.isSNI_one_comp_of_uniformRefresh`, `IsProbingSecure.isSNI_one_of_uniform_refresh` | Both give 1-SNI for a one-probe secure gadget after a uniform 1-NI stage. B4 allows that stage to change the secret and assumes a surjective intermediate encoding. B1 uses an identity refresh and assumes inhabited coins for the second gadget. Neither set of hypotheses subsumes the other in general. | Inspection |

### Uniformity and simulation

| Directions | Statements | Implication and scope | Check |
| --- | --- | --- | --- |
| C2a, X5 | `IsSNI.isUniform_output`, `IsSNI.uniform_output` | Fix the input sharing. Both require the decoded function at the selected port to reach every value. C2a uses a positive share count and cancellation. X5 permits arbitrary output encodings and assumes inhabited coins. On common hypotheses, uniformity on the sharing subtype and equality in distribution with its value map imply each other. Empty coins give zero counts. | Library, see Joined theorems |
| A1, C2a, B4 | `OutputsSimulatable.hasUniformOutput`, `IsSNI.outputsSimulatable`, `MixedPINI.isUniform_outputs_of_isSNI`, `IsSNI.hasUniformOutput_xorRefresh`, `IsSNI.isUniform_xorRefresh`, `IsSNI.isUniform_addRefresh` | SNI supplies A1's output simulation. A1 can use this weaker assumption alone. On a finite alphabet, fixing all other shares makes the last coordinate map bijective by cancellation. Thus full uniformity implies B4's uniform projection and the refresh projections. Conversely the projection determines the sharing given the secret. A1's `IsSNI.card_pow_dvd` and B4's divisibility result then agree for positive share counts. | Library for the forward specializations below. Inspection for the converse. |
| A1, B4 | `IsSNI.card_pow_dvd`, `MixedPINI.card_pow_dvd_card_of_isSNI` | For a positive number of output shares and a finite inhabited alphabet, each theorem implies the other via the two encoding equivalences in `Joined`. | Scratch, both directions |
| A3, A4 | `IsLooseNI`, `MultRandomness.IsLooseNI` | The definitions are equivalent at every order. They use the same bound on the number of shares of each input. The bridge transfers `MaskedCircuit.isLooseNI_iff_isNI` to the A4 definition for complete circuits with finitely many inputs, a finite inhabited value type and order less than the input share count. | Library, `isLooseNI_iff_multRandomness` by `Iff.rfl`. Scratch for transfer. |
| A4, B4 | `MultRandomness.isUniform_outputs_of_isLooseNI`, `MixedPINI.isUniform_outputs_of_isSNI` | For multiplication over a finite commutative ring both give a uniform tuple after deleting one output share. SNI implies loose NI via `IsSNI.isNI` and `IsNI.isLooseNI`. A4 needs only loose NI. B4 allows general functions. Neither theorem implies the full other statement. | Scratch for the A4 conclusion from SNI. Inspection for reindexing. |
| B1, X5 | `RandomFreeB2A.hasUniformOutput_of_isProbingSecure`, `IsProbingSecure.uniform_output`, `IsProbingSecure.uniform_on_sharings` | Now sample a uniform sharing of the input secret. The general X5 theorem implies B1 for two additive output shares via `RandomFreeB2A.sameDist_single`. The unary X5 theorem allows other output encodings and share counts. B1 permits several inputs. Neither specialized statement implies the other. | Scratch for X5 to B1 |
| C2b, X3, X5 | `isUniform_a2b_outputSharing`, `ksA2B_outputSharing_isUniform`, `IsProbingSecure.uniform_on_sharings` | C2b uses correctness and preservation of the second share. X5 uses probe security. Both apply to `ksA2B` by `ksA2B_output`, `ksA2B_implements` and `ksA2B_isProbingSecure`. Neither general hypothesis implies the other. These statements average over input sharings. | Scratch for `IsProbingSecure.uniform_conversion` on `ksA2B`, `A2BCostAlt.fast` and `A2BCostAlt.reuse`. |
| C1, A3, B4, X5 | `IsSNI.isPINI`, `IsPINI.of_pred`, `IsSNI.isPINI_each_order` | C1 followed by A3 gives B4 at every order with one input and at most one output. This specialization does not give A3 for arbitrary PINI gadgets. It implies PINI at every order for `oneWordB2A` via `oneWordB2A_isSNI`. | Scratch |
| A3, D | `IsSNI.lt_of_implements`, root `not_isSNI_of_implements` in Appendix A of `docs/paper/report.md` | For inhabited coins and a surjective input decoder, A3 implies D's exclusion at the output share count when one port takes two values. D uses two actual input sharings, so its proof can also cover a decoder that misses a secret. | Scratch for A3 at the output share count. Inspection of D's additional cases. |
| A3, C1 | `iswMul_fanOut_isProbingSecure_iff`, `iswMul_comp_dup_not_isNI`, `squareIsw_two_not_isProbingSecure`, `squareIsw_not_isNI` | With positive width the two-share examples agree. A3 gives exact probing orders for repeated inputs. C1 excludes order-one NI for every share count at least two in its network. Neither subsumes the other model or all orders. | Inspection |
| C2c, A4 | `modMul_implements`, `modMul_isSNI`, `MultRandomness.le_randomness_of_isNI` | Together they give `d ≤ (modMul (d+1) q).randCount` for nontrivial `ZMod q`. Neither individual statement gives both the witness and the bound. | Scratch |
| C2c, A1 | `modRefresh_implements`, `modRefresh_isSNI`, `IsSNI.isUniform_addRefresh` | Together they give uniformity on every proper subset of output shares of `modRefresh n q` for positive `q`. Correctness alone gives no such law. | Scratch via `Joined.refresh_uniform_restrict`. Also checked the general A1 XOR and additive specializations. |
| X5, C4 | `oneWordB2A_isProbingSecure`, `MaskedCircuit.complete_build`, `MaskedCircuit.hasAmplificationOrder` | Together they give amplification order two for `oneWordB2A k` at positive width. The general implication requires a complete circuit and a surjective input encoding. | Scratch |

### Arithmetic to Boolean conversion

Use two shares at width 32. All counts here are word operations. Each row
is a separate circuit. None of the security statements for one program
implies the security of another program.

| Direction and circuit | Gates | Random words | AND or nonlinear count | Security | Evidence |
| --- | ---: | ---: | --- | --- | --- |
| C2a `cgvA2B 2 32` | 389 | 34 | `secAdd_xorNonlinearCount_eq` counts the adder only | 1-SNI | `cgvA2B_size`, `cgvA2BGates_eq`, `cgvA2B_randCount`, `cgvA2BRand_eq`, `cgvA2B_isSNI` |
| C2b `ksA2B 32` | 137 | 3 | 38 AND | One probe. `ksA2B_not_isNI` excludes 1-NI at widths at least two. | `ksA2B_size`, `ksA2B_randCount`, `ksA2B_andGateCount`, `ksA2B_isProbingSecure` |
| X3 `A2BCostAlt.fast 32` | 81 | 1 | 30 nonlinear | One probe | `A2BCostAlt.fast_spec`, `A2BCostAlt.randCount`, `A2BCostAlt.nonlinear` |
| X3 `A2BCostAlt.reuse 32` | 78 | 1 | 28 nonlinear | One probe | `A2BCostAlt.reuse_spec`, `A2BCostAlt.Reuse.nonlinear` |

The scratch checks prove all the numeric costs in this table.
For positive `k`, C2a uses `12*k+5` gates
and `k+2` random words. C2b uses `28*R-3` gates, including `8*R-2` AND gates,
where `R = ksRounds k = max (Nat.clog 2 (k-1)) 1`. X3 forwards widths zero and
one at zero cost. At larger widths both X3 circuits use one random word.
Take each circuit's own `exponent k` as `e` and `A2BCostAlt.rounds k e` as
`m`. Then `fast` costs `13+16*e+5*m`. For `reuse` the cost is nine for
`m = 0`, `13+5*m` for positive `m` and zero `e`, and `10+16*e+5*m` otherwise.
X3 counts an OR among the nonlinear operations.

| Directions | Statements | Implication and scope | Check |
| --- | --- | --- | --- |
| A2, C2a, C2b, X3 | `le_andCount_of_a2b`, `le_andCount_of_a2b_shares` and the four sizes above | A2 uses `boolSignature`, ports `Fin 1 × Fin k` and correctness after `Gadget.packWords`. With at least two input shares, the bound is `k-1` bit AND gates. With more than `2^e` shares the bound is `2^e*(k-1-e)`. Neither implies a lower bound of the same value on word AND gates or on `xorNonlinearCount`. At width 64, C2b uses 46 word AND gates and the bit bound is 63. Word sizes also give no bit upper bound without a translation. | Library, `Joined.ksA2B_wordAnd_lt_bitBound` and the bit minima below |

## Joined theorems

The declarations below are kernel checked in `Masking.Explore.Joined`. Names
in this table are relative to `Masking.Joined`. All results here are D.

| Name | Result and proof |
| --- | --- |
| `b2a_randCount_minima` | For two shares and `2 ≤ k`, `niComplexity` and `sniComplexity` for identity B2A at order one both equal one with cost `MaskedCircuit.randCount`. B1 bounds NI from below. NI costs at most SNI. The well-formed B4 circuit bounds SNI from above. |
| `MatchesShares`, `le_andCount_of_matchesShares` | Each well-formed bit program matching both shares of a correct two-share word A2B converter for all inputs and coins has at least `k-1` AND gates. Correctness transfers through `Gadget.packWords`, so A2 applies. |
| `minCost_of_keepsSecond` | If the converter keeps the second share, the minimum is exactly `k-1` for every width. A2's `exists_circuit_addBits` computes the sum. `HasAndProgram.xorFamily` masks it with the second input. `exists_maskedCircuit` selects both outputs. These operations preserve the AND count. |
| `ksA2B_bitCost`, `fast_bitCost`, `reuse_bitCost` | The three word programs meet the hypotheses. The exact minimum for the corresponding bit implementations holds also at widths zero and one. |
| `wordAnd_upper`, `ksA2B_wordAnd_lt_bitBound` | At `k ≥ 4` each original program uses at most `8*(k-1)` word ANDs. Use C2b's exact count and X3's size bounds. The width 64 calculation proves that the bit lower bound cannot apply directly to the word count. |
| `fixesShare_iff_cancellative`, `cancellative_iff_shareBijective` | B4's `MixedPINI.FixesShare` and C2a's `Encoding.IsCancellative` reorder the hypotheses. For a finite alphabet these are equivalent to A1's `Encoding.IsShareBijective`. |
| `uniform_of_outputsSimulatable`, `uniform_of_isSNI` | Assume correctness and surjectivity at the chosen output port on actual input sharings. A1 gives identical laws after deleting any one position. X5's `uniformSharing_of_projections` gives uniformity on the subtype of valid sharings. Empty coins give zero counts. This proves C2a's conclusion for every share count without a cancellation hypothesis. Full-order SNI supplies the simulation hypothesis. |
| `hasUniformOutput_of_isSNI`, `b2a_uniform` | Applying the subtype value map gives A1's `HasUniformOutput` and X5's `SameDist` statement. The B2A case permits different positive input and output share counts. |
| `uniform_restrict_of_isSNI`, `uniform_except_of_isSNI` | Cancellation gives uniformity on every proper subset of output shares. Reindexing the complement of a singleton gives the B4 projection. |
| `xorRefresh_uniform`, `refresh_uniform_restrict` | A Boolean refresh has the full uniform law. Every refresh with a share-bijective encoding on an inhabited finite alphabet gives uniform proper projections, including the Boolean and additive cases of A1. |
| `randomFree_output_eq`, `wordCircuit_isRandomFree` | The B1 and X4 programs agree on both shares. The X4 program satisfies B1's full specification. |
| `oneRand_program_ne`, `oneRand_output_eq` | Inspection of the first line distinguishes the B4 and X5 programs in Lean. Replacing the coin by its XOR with the second input identifies their outputs. |

## Changes that the base files need

No base declaration needs a change for the build. The following documentation
edits are outside this worktree's assignment. I left the files unchanged.

| Location | Evidence | Exact replacement text |
| --- | --- | --- |
| `README.md`, Status, declaration count | Both final audits | `\| Declarations \| 3740 \|` |
| `README.md`, introduction to negative results | The five listed results cover only part of the merged tree. For example, `Masking.ksA2B_not_isNI` gives another one. | The following five examples show that a gadget can fail a security notion. |
| `README.md`, claim about evaluation of each concrete theorem | `MaskingTest` has no separate evaluation of every statement. For example, the original evaluation list does not cover `Masking.addGadget_isPINI`. | The tests evaluate selected statements about concrete gadgets on small parameters. |
| `README.md`, Build, after `lake build MaskingTest` | The longer group has its own target. | Run `lake build MaskingTest.Slow2` for the longer tests. |
| `docs/research/02-conversion-algorithms.md`, line 131 | At width two, `Masking.RandomFreeB2AAlt.two_conversion` gives `(goubinPhi a b, b)`. By `Masking.RandomFreeB2AAlt.two_output_toggles`, both bits of the first share ignore bit one of `b`. Both bits of the second share ignore bit zero of `a`. No output bit depends on all four input bits. | The dependence of an output bit on the input bits varies with the conversion and the sharing. The degree argument below applies to the decoded A2B sum. |

## Not done and open points

* A lower bound of `k-1` for the number of word ANDs is false. The exact
  bit minima specify the two output shares. Security of the internal bit
  wires and a cost-preserving translation of all word gates are **not proved**.
* The SNI uniformity theorem needs a reachability hypothesis. For example,
  a gadget with a single constant zero wire for both output shares, singleton
  coins and constant zero function is correct and SNI. With Boolean shares
  it only outputs `(false,false)` and never `(true,true)`. Both decode to
  zero. The kernel checked this counterexample in scratch (D).
* The table distinguishes the implications checked in Lean from the comparisons
  by inspection. The latter and the converses marked as inspection are **not
  proved** in this integration. The local scratch checks are outside the library.
* B3, B5, C3 and X6 belong to round two. This build covers the files present
  on `integration/all`.

## Sources

* V. The local `README.md`, module lists, `Audit.lean`,
  `docs/research/README.md` and the Important helpers section of
  `docs/proofs/REPORT.md`.
* V. The Results and Notes for the coordinator sections where present in
  `docs/directions/` for A1, A2, A3, A4, B1, B4, C1, C2a, C2b, C2c, C4, D,
  X3, X4 and X5. X1 and X2 have test modules in `MaskingTest/Review/`.
  The labels apply only to the local sections.
* V. The Lean statements named in the tables, the cost model discussion
  in `docs/research/02-conversion-algorithms.md`, the proof of
  `not_isSNI_of_implements` in Appendix A of `docs/paper/report.md`,
  and the build and audit output.
* D. The comparisons, proof combinations, cost calculations and counterexamples
  in this report.
* M. No literature claims from memory.

## How to check

Run one command at a time from the worktree root.

```
lake build Masking
lake build Masking.Security.LooseNIBridge
lake build Masking.Explore.Joined
lake build Masking MaskingTest audit
lake exe audit
lake exe audit --sorry
lake build MaskingTest.Slow2
git diff --check
```

For each row of the test table, run `/usr/bin/time -p lake build MaskingTest.NAME`
with the module name in the first column in place of `NAME`. For a cache hit,
`/usr/bin/time -p lake env lean MaskingTest/Security.lean` illustrates the
separate timing command. The check for all 8308 constants is in
`lake build MaskingTest.Review.X1.Trust`.

In this worktree the two local checks are `lake env lean .scratch/Overlap.lean`
and `lake env lean .scratch/Consequences.lean`. Git ignores these files.
All the joined theorems build with the library alone.

## Deviations from the rules

None.

# Round 2

Counts and timings in this part describe round 2. Round 3 updates the library,
both import groups, the build and the audit below.

## Goal

Integrate the base corrections, C3, B5 and X6 with the round 1 tree.
Check the imports, both test groups and all three modes of the wider audit.
Compare the overlapping results and prove the joint statements in Lean.

## State of the merged tree

### Results

| Check | Result |
| --- | --- |
| Initial `lake build Masking` | Build completed successfully (4257 jobs). |
| After grouping the imports | All 194 files under `Masking/` had one direct public import each. |
| Initial `lake build Masking MaskingTest audit` | Build completed successfully (4406 jobs). |
| Initial `lake exe audit`, `lake exe audit --sorry`, `lake exe audit --list` | Each examined 10315 constants. Each reported zero uses of `sorry` and zero other disallowed axioms. Both detail lists were empty. |
| Final library modules | 196 files under `Masking/`, each with one direct public import, plus the root `Masking.lean`. |
| Final test modules | 89 individual modules. The default group imports 81 and the separate group imports eight. The sets are disjoint. The two group files are additional modules. |
| Final `lake build Masking` | Build completed successfully (4261 jobs). |
| Final `lake build Masking MaskingTest audit` | Build completed successfully (4432 jobs). |
| Final `lake build MaskingTest.Slow2` | Build completed successfully (4287 jobs). The group took 516.06 seconds, including 511 seconds for `MaskingTest.Slow` and 513 seconds for `MaskingTest.Tools.FastCheck.Slow` in the same build. |
| Final `lake exe audit` | 10324 examined, 0 with `sorry`, 0 with other disallowed axioms. Exit code 0. |
| Final `lake exe audit --sorry` | 10324 examined, both counts zero, no names listed. Exit code 0. |
| Final `lake exe audit --list` | 10324 examined, both counts zero, no names listed. Exit code 0. |
| Final `MaskingTest.Review.X1.Trust` | The inventory evaluation selected all 10324 constants and all 133 instances. It found zero forbidden dependencies. |

The selector in `Audit.lean` now checks the defining module of each imported
constant. This includes private declarations, instances and generated proofs.
The round 1 audit used a different selector. The inventory also printed the
compiler's unsafe flag on 18 generated `ctorIdx._impl` constants. The selector
included all of them. All three final audits printed the same output.

```text
declarations examined: 10324
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

## Corrections for the merge

| File | Evidence | Change |
| --- | --- | --- |
| `Masking.lean` | The initial library build passed. The Robust imports split the gadget group. The other two new groups followed the round 1 joint results. | Group all imports by directory. Describe Robust, Tools.FastCheck and Explore.Refresh4 in the layer list. |
| `MaskingTest.lean`, `MaskingTest/Slow2.lean` | A scratch import of `MaskingTest.Review.X1.Trust` followed by `MaskingTest.Tools.FastCheck.Benchmark` gave `error: import MaskingTest.Tools.FastCheck.Benchmark failed, environment already contains 'main' from Audit`. | Import the short benchmark module in the default group. Put the trust inventory, which imports `Audit`, in the separate group. Keep both entry points unchanged. |

All library imports remain present. No existing public statement changed.

## Test modules

Each row gives the elapsed time of a separate named build, including startup,
and the module time that Lake printed. Times are in seconds. The names omit
`MaskingTest.`. I used about 60 seconds of module time as the threshold.
The two groups are separate Lean import environments.

| Module | Named build | Module time | Imported by |
| --- | ---: | ---: | --- |
| `Robust.Util` | 1.93 | 0.959 | MaskingTest |
| `Robust.Checker` | 1.90 | 0.986 | MaskingTest |
| `Robust.Gadgets` | 2.24 | 1.3 | MaskingTest |
| `Explore.Refresh4.Checker` | 3.66 | 2.5 | MaskingTest |
| `Explore.Refresh4.Gadgets` | 12.95 | 11 | MaskingTest |
| `Explore.Refresh4.Generic` | 13.86 | 12 | MaskingTest |
| `Explore.Refresh4.SearchBits` | 22.57 | 21 | MaskingTest |
| `Explore.Refresh4.SearchFive` | 76.55 | 75 | Slow2 |
| `Tools.FastCheck.Agreement` | 33.73 | 32 | MaskingTest |
| `Tools.FastCheck.Benchmark` | 2.79 | 1.7 | MaskingTest |
| `Tools.FastCheck.Cross` | 21.90 | 20 | MaskingTest |
| `Tools.FastCheck.Examples` | 3.09 | 1.0 | MaskingTest |
| `Tools.FastCheck.Kernel` | 4.74 | 3.6 | MaskingTest |
| `Tools.FastCheck.Slow` | 512.12 | 510 | Slow2 |

All thirteen incoming modules and the new Cross module passed.
The build compiled `main` in `Tools.FastCheck.Benchmark` without running it.
The guards in the search and agreement files are evaluations. The six
examples in `Tools.FastCheck.Kernel` are kernel proofs.
The grouped builds also covered all 75 individual round 1 modules. Before the
new joint results, `MaskingTest` passed with 4420 jobs and `MaskingTest.Slow2`
passed with 4283 jobs in 518.63 seconds.

## Additions to the overlap table

Names are relative to `Masking` unless they start with `MaskingTest`.
Library and scratch proofs are kernel checks. Inspection compares the stated
hypotheses and conclusions. Each row describes a derivation of this project (D).

### Simulation and randomness

| Directions | Declarations | Scope | Check |
| --- | --- | --- | --- |
| A3, X6 | `Simulatable.inter`, `FastCheck.simulatable_inter`, `simulatable_iff_simSupport_subset`, `FastCheck.simulatable_iff_leastShares` | A3 proves binary intersection for arbitrary input indices. X6 assumes finite indices. On the full product, `simSupport` equals `FastCheck.leastShares` even for infinitely many inputs. Both characterize simulation for finite indices. The infinite example `exists_simSupport_empty_not_simulatable` shows why equality alone does not give a simulator. | Library proof, `FastCheck.leastShares_eq_simSupport` |
| A3, B5, X6 | `simulatable_iff_neededShares`, `neededShares_subset`, `isSNI_iff_neededShares`, `isSNI_iff_card_simSupport`, `FastCheck.Support.least_eq` | For finite input and observation indices, a tape of word values and `IsXorAffineObs`, the three families agree. Thus both SNI tests count the same indices for each joint observation. Without affinity B5 proves the subset condition for any simulation. | Library proofs, `neededShares_eq_simSupport`, `neededShares_eq_leastShares` |
| A1, B5 | `MaskedCircuit.le_randCount_of_xorRefresh`, `exists_refresh_four_three_random`, `fourRefresh`, `isLeast_randCount_four_one` | At positive width the A1 bound is the share count minus one. Four shares cost three words at widths at least two. At width one the minimum is four. A1 alone gives only three as the lower bound there. | Library proofs in Joined theorems below |
| A1, B5 | `minCost_outputsSimulatable_xorRefresh`, `exists_precomputed_refresh_iff`, `not_isSNI_of_precomputesMasks`, `wideRefresh_precomputesMasks` | With four shares, output simulation alone costs three words at each positive width. For full 3-SNI with three words, requiring `PrecomputesMasks` raises the width threshold from two to three. At width two the exclusion covers all gates of arity at most two. The condition concerns the wires used to compute each mask. Its value may depend only on the tape even when its computation reads shares. | Inspection of library proofs |
| C3, A4 | `hpc2Shares_implements`, `hpc2Shares_isRobustPINI`, `RegisterCircuit.isExtension_glitchExt`, `IsRobustPINI.isPINI`, `IsPINI.isNI`, `MultRandomness.le_randomness_of_isNI_bool`, `MultRandomness.le_randomness_of_isNI` | For `n = d + 1`, HPC2 has two inputs, one output and a tape of `n * (n - 1) / 2` bits. Robust PINI at order `d` gives standard NI at that order. The Boolean theorem gives `d ≤ (hpc2Shares (d + 1)).randCount` directly. All ring hypotheses also hold with Mathlib's Boolean ring. Multiplication is AND and `MultRandomness.sum_eq_boolEncoding_decode` identifies the additive decoder with XOR. Registers do not affect the hypotheses. The bound is tight for one and two shares. | Scratch proofs of the tape count and both applications. Inspection of tightness. |

The scratch proof of the ring application uses the following declarations.
The sum equality accounts for the different definitions of the two decoders.

```lean
import Masking
import Mathlib.Algebra.Ring.BooleanRing

open Masking

theorem hpcNI (d : ℕ) :
    IsNI ((hpc2Shares (d + 1)).toGadget (regInterp boolInterp)) d :=
  ((hpc2Shares_isRobustPINI (d + 1) d).isPINI
    ((hpc2Shares (d + 1)).isExtension_glitchExt _)).isNI

theorem bool_add_encoding (n : ℕ) : addEncoding n Bool = boolEncoding n :=
  congrArg (Encoding.mk (n := n) (V := Bool)) (funext MultRandomness.sum_eq_boolEncoding_decode)

example (d : ℕ) : d ≤ (hpc2Shares (d + 1)).randCount := by
  refine MultRandomness.le_randomness_of_isNI ?_ (hpcNI d)
  rw [bool_add_encoding]
  exact hpc2Shares_implements (d + 1)
```

### What the verified decisions check

The equivalences are `fastIsSNI_iff`, `fastIsNI_iff`, `fastIsPINI_iff` and
`fastIsProbingSecure_iff`. The supplied instances `FastCheck.wordModel` and
`FastCheck.boolModel` interpret word and bit circuits. Probing requires an
input encoding. PINI requires equal input and output share counts.

| Directions | Declarations | Scope | Check |
| --- | --- | --- | --- |
| B5, X6 | `MaskingTest.Refresh4.linViolation`, `MaskingTest.Refresh4.distViolation`, `MaskedCircuit.isSNI_iff_neededShares`, `fastIsSNI` | X6 decides the whole standard SNI property for either test's word circuits. B5's linear test first requires zero XOR nonlinear count. Its distribution test enumerates values. The fast Boolean answer supplies neither the first violating pair nor a verification of the elimination code. NI, PINI and probing have separate budgets and tests. | Scratch proof from `fastIsSNI_iff` to the B5 cardinality criterion. Inspection of the two test functions. |
| C3, X6 | `MaskingTest.Robust.agrees`, `MaskingTest.Robust.Table.notions`, `fastIsProbingSecure`, `fastIsNI`, `fastIsSNI`, `fastIsPINI` | All four standard checks apply to singleton extensions. For register gates the standard interpretation can use `FastCheck.direct` with `regInterp boolInterp`. The four functions have no extension map. A robust probe observes a union of cones at the cost of the original probe set. This also affects output requests. | Inspection and scratch proofs of standard properties below |
| C4, X6 | `MaskingTest.RandomProbing.coeffs`, `MaskingTest.RandomProbing.failureSets`, `isProbingSecure_iff_failureCoeff`, `IsNI.not_isThresholdFailure` | On all wires, `fastIsProbingSecure` decides whether all coefficients through order `t` vanish. NI suffices to exclude `IsThresholdFailure` up to `t` for threshold `t`. C4 can fix wires, vary the leaking subset, or use a fixed simulation allowance independent of the size of a set. None of the four decisions enumerates failures, gives their counts or computes `failureFn` or `IsRandomProbingSecure` at a probability. | Scratch proof of the zero coefficient equivalence for word circuits. Inspection of the remaining scope. |

### Glitches and composition

| Directions | Declarations | Scope | Check |
| --- | --- | --- | --- |
| C3, base | `isRobustProbingSecure_singleton_iff`, `isRobustNI_singleton_iff`, `isRobustSNI_singleton_iff`, `isRobustPINI_singleton_iff` | With singleton probes the notions coincide. Under `Gadget.IsExtension`, each robust notion implies its standard counterpart at the same order. Register circuits satisfy the condition for `RegisterCircuit.glitchExt`. | Library proofs, `IsRobustProbingSecure.isProbingSecure`, `IsRobustNI.isNI`, `IsRobustSNI.isSNI`, `IsRobustPINI.isPINI` |
| C3, base | `IsRobustSNI.isRobustNI`, `IsRobustPINI.isRobustNI`, `IsRobustNI.isRobustProbingSecure`, `IsRobustNI.all_orders`, `IsRobustPINI.all_orders` | Robust SNI and PINI imply robust NI. Robust NI gives robust probing security for a private input encoding at that order. Robust NI and PINI at the input share count minus one imply the same respective notion at all orders. | Library proofs |
| C3, C1 | `Simulatable.comp_ext`, `IsRobustPINI.comp`, `IsRobustPINI.par`, `IsRobustPINI.mapInputs`, `IsRobustPINI.comapOutputs`, `IsPINI.append`, `Network.isPINI_select` | Both use independent tapes and permit fan-out. C3's sequential rule needs `Gadget.IsExtension` for the first stage and `Gadget.IsInputMap` for the second. `compExt` follows only marked inputs. `RegisterCircuit.inputSrc` marks every share input. C1 retains earlier outputs through `Gadget.append` and composes standard PINI cells on an entire network. | Scratch proof of standard PINI for an arbitrary append of two robust PINI cells with valid extensions. Inspection of the graph and cone rules. |
| C3, C1 | `IsRobustNI.comp`, `IsRobustSNI.comp_isRobustNI`, `Network.isNI_of_singlePath`, `Network.isSNI_of_singlePath`, `Network.isNI`, `Network.isSNI` | C3 needs one intermediate sharing and the same extension and input conditions. Robust NI followed by robust NI gives robust NI. Robust NI followed by robust SNI gives robust SNI. C1 uses NI cells and either `Network.SinglePath` with SNI marks or `Network.SingleUse` with at most one output per cell. For SNI each selected output must come from an SNI cell. These graph rules concern standard observations. | Inspection |

For two shares at order one, each tuple below gives probing security, NI,
SNI and PINI in that order. The encoding is `boolEncoding 2`.

| Gadget | Standard | Glitch extended | Evidence |
| --- | --- | --- | --- |
| `domAnd` | yes, yes, yes, no | no, no, no, no | Library proofs `domAnd_isSNI`, `domAnd_isProbingSecure`, `domAnd_not_isPINI`, `domAnd_glitchExt_out`, `domAnd_not_isRobustProbingSecure`. The cone for output zero contains both shares of the second input. |
| `domAndReg` | yes, yes, yes, no | yes, yes, no, no | Library proofs `domAndReg_isRobustNI`, `domAndReg_not_isRobustSNI`, `domAndReg_not_isRobustPINI`. Scratch proofs of standard SNI and failure of standard PINI. |
| `domAndRegOut` | yes, yes, yes, no | yes, yes, yes, no | Library proofs `domAndRegOut_isRobustSNI`, `domAndRegOut_not_isRobustPINI`. Scratch proof of failure of standard PINI. |
| `hpc2` | yes, yes, yes, yes | yes, yes, no, yes | Library proofs `hpc2_isPINI`, `hpc2_isRobustPINI`, `hpc2_not_isRobustSNI`. Scratch proof of standard SNI. |

The remaining entries follow by the implications above and privacy of
`boolEncoding 2` at order one. The four scratch decisions use
`FastCheck.Support.sni_iff` or `FastCheck.Support.pini_iff` and `decide +kernel`.

## Joined theorems

The seven public theorems below are kernel proofs in the library (D).
The refresh circuits use `wordSignature k`, one input and one output.
Both use XOR decoding. The cost counts declared random words.

| Module | Declaration relative to `Masking` | Result and proof |
| --- | --- | --- |
| `Masking.Explore.Joined2` | `Joined.randCount_ge` | For every n and positive k, correctness for the unique port and SNI at order n − 1 imply `n - 1 ≤ c.randCount`. The one-port function in B5 agrees with the identity in A1. No layout assumption is needed. |
| `Masking.Explore.Joined2` | `Joined.isLeast_randCount_four_of_two_le` | At k ≥ 2 the least count among four-share circuits satisfying `IsStrongRefresh` is three. The 18-gate witness comes from `exists_refresh_four_three_random`. The preceding bound excludes every smaller count. |
| `Masking.Explore.Joined2` | `Joined.sniComplexity_xorRefresh_four` | At k ≥ 2 the order-three `sniComplexity` of the four-share identity refresh with cost `MaskedCircuit.randCount` equals three. The well-formed witness is `fourRefresh`. |
| `Masking.Explore.Joined2` | `Joined.sniComplexity_xorRefresh_four_one` | At k = 1 the same minimum equals four. Use `isLeast_randCount_four_one` and `ringRefresh_four_isSNIImpl`. In both cases `isSNIImpl_iff` gives the lower bound on the well-formed class and `sniComplexity_le` gives the upper bound. |
| `Masking.Security.LeastSetBridge` | `FastCheck.leastShares_eq_simSupport` | For any input index type, finite randomness and decidable equality of observation values, changing one share can change the law exactly when every simulation family contains that share. Use `Simulatable.simSupport_subset` and `simulatable_of_not_dependsOnShare`. |
| `Masking.Security.LeastSetBridge` | `neededShares_eq_simSupport` | For a finite input type with decidable equality, finite observation indices, word shares, word randomness and an XOR-affine observation, B5 gives a least family. Apply `eq_simSupport_of_isLeast`. |
| `Masking.Security.LeastSetBridge` | `neededShares_eq_leastShares` | Under the same hypotheses the cancellation family equals the X6 family by transitivity. This covers zero width and zero random words as well. |

### Decisions in MaskingTest.Tools.FastCheck.Cross

The following times come from `#time` in the named build. They measure one
command each, in milliseconds, with synchronous elaboration. Each proof uses
the corresponding X6 equivalence and `decide +kernel`. Each evaluation uses
`#guard`. Only the nine proofs establish the stated instances in the kernel.

| Direction | Circuit or gadget | Property | Answer | Check | ms |
| --- | --- | --- | --- | --- | ---: |
| B5 | `ringRefresh 4 1` | 3-SNI | yes | Evaluation | 737 |
| B5 | `fourRefresh 1` | 3-SNI | no | Evaluation | 56 |
| B5 | `fourRefresh 2` | 2-SNI | yes | Evaluation | 9630 |
| B4 | `goubinB2AOneRand 2` | 1-SNI | yes | Kernel proof | 1518 |
| B4 | `goubinB2AOneRand 1` | 2-PINI | yes | Kernel proof | 1246 |
| X5 | `oneWordB2A 2` | 1-SNI | yes | Kernel proof | 1485 |
| X5 | `oneWordB2A 2` | One probe with `xorEncoding 2 2` | yes | Kernel proof | 945 |
| C2c | `b2aBit 2 3` | 1-NI | yes | Kernel proof | 574 |
| C2c | `b2aBit 2 3` | 1-SNI | no | Kernel proof | 139 |
| C2c | `b2aBit 2 4` | 1-SNI | yes | Kernel proof | 1557 |
| A3 | `crossXor 0 1` | One probe with `xorEncoding 2 1` | yes | Kernel proof | 92 |
| A3 | `crossXor 0 1` | 1-NI | no | Kernel proof | 253 |

The C2c examples range over every residue as an input share. A local
`FastCheck.Model` uses `modInterp` and `FastCheck.direct`. At positive modulus
the residue type reduces to a finite index type. A3's `crossXor` is a semantic
gadget. The test enumerates its five wires and singleton tape directly with
`FastCheck.prepare` and `FastCheck.probing_iff`.

## Changes that the base files need

No base Lean declaration or audit change is necessary. The README uses the
wider audit count, labels the five negative results as examples, describes
selected evaluations and gives both test commands. It lists all 20 directions
and the layers of the merged tree. Lean accepted the declaration names in
the README with `#check`. The base corrections to research note 02 already
explain the pass-through example and the packed bit argument.

## Not done and open points

* B3 belongs to a later round. I did not run the timed benchmark grids.
* Cross uses order two for the positive width-two `fourRefresh` evaluation.
  B5's library theorem `fourRefresh_isSNI` proves order three for every k ≥ 2.
* Correctness of the specialized C3, B5 and C4 test checkers is **not proved**
  by the X6 equivalences. The table marks the comparisons by inspection.
  The scratch proofs are local checks outside the audited library.

## Sources

* V. The round 1 integration report, local README, import lists, `Audit.lean`,
  `docs/reviews/BASE.md`, `docs/research/README.md` and Important helpers in
  `docs/proofs/REPORT.md`.
* V. Results and Notes for the coordinator in `docs/directions/B5.md`,
  `docs/directions/C3.md` and `docs/directions/X6.md`. The statements in the
  tables, the relevant checker definitions, and the build and audit outputs.
  The labels apply to the indicated local text only.
* D. The new proofs, comparisons, measured build and command times, and import checks.
* M. No literature claims from memory.

## How to check

Run the commands separately from the worktree root.

```text
lake build Masking
lake build Masking.Security.LeastSetBridge
lake build Masking.Explore.Joined2
lake build Masking MaskingTest audit
lake exe audit
lake exe audit --sorry
lake exe audit --list
lake build MaskingTest.Slow2
git diff --check
```

For each row in the test table, use the first column in place of NAME in
`/usr/bin/time -p lake build MaskingTest.NAME`. A cached build may replay earlier
timings. The command `lake env lean MaskingTest/Tools/FastCheck/Cross.lean`
elaborates the timed checks again. The local scratch commands in this worktree
are `lake env lean .scratch/Round2.lean`, `lake env lean .scratch/ReadmeNames.lean`
and `lake env lean .scratch/ReportNames.lean`. The last two check declaration
names in the README and in the overlap and joint result tables.

## Deviations from the rules

All new tests follow the timing rule. The short round 1 trust inventory moved
to the separate group because both executable modules define `main`.
No resource limits changed.

# Round 3

## Goal

Integrate B3 with the reviewed directions. Compare the two-share A2B models,
prove bounds for their common cost and check the small circuits with X6.
Update the README, the technical report and its theorem index.

## State of the merged tree

### Results

| Check | Result |
| --- | --- |
| After grouping B3 | 206 modules under `Masking/`, 85 default tests and 15 separate tests. Each file has one direct import in the relevant lists. |
| Grouped build before the joint proofs | `lake build Masking MaskingTest audit` passed with 4460 jobs. The coordinator's incoming build had 4452 jobs. |
| Grouped audit before the joint proofs | Each of the three modes examined 10963 constants. Both violation counts were zero. |
| Final library imports | 207 files under `Masking/` and the root give 208 modules. Each file has exactly one direct public import. |
| Final test imports | 86 default and 15 separate individual modules give 101 distinct tests. With the two group files there are 103 modules. |
| Final builds | `lake build Masking` passed with 4283 jobs. `lake build Masking MaskingTest audit` passed with 4464 jobs. |
| Final audit | `lake exe audit`, `lake exe audit --sorry` and `lake exe audit --list` each exited successfully with the output below. Neither listing printed a name. |
| X1 trust inventory | The evaluation selected all 10989 constants and all 138 instances. It found zero forbidden dependencies. The compiler marked 20 generated `ctorIdx._impl` constants as unsafe. The audit includes them. |
| Technical report | 2562 public library theorems with source locations. The index selects 512 library and 20 test theorems. The additions are 28 B3 and 14 joint results. |

```text
declarations examined: 10989
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

I compared the module paths under each directory with the direct imports.
The comparison excludes the group file `MaskingTest/Slow2.lean` from the
individual tests. Both lists cover their files exactly once.

## Corrections for the merge

| File | Evidence | Change |
| --- | --- | --- |
| `Masking.lean` | The root already imported all ten B3 modules. | Describe the full word minimum and the X3 circuit families in separate entries. |
| `MaskingTest.lean`, `MaskingTest/Slow2.lean` | The eleven B3 modules had individual builds. | Assign each module to one group using the coordinator's times. |
| `Masking/Explore/Joined3.lean`, `MaskingTest/Tools/FastCheck/Cross2.lean` | B3 shares an implementation predicate with X3. X6 accepts additive inputs. | Add the proofs below. Import Joined3 in the library and Cross2 in the default group. |

## Test modules

The names in this table follow `MaskingTest.Explore.A2BCost.`.
The coordinator measured these module times in seconds. The groups share
the search engine as a dependency. Only the default group imports it directly.

| Module | Seconds | Direct importer |
| --- | ---: | --- |
| `Search` | 3 | MaskingTest |
| `Checks` | 7 | MaskingTest |
| `SearchBeam` | 43 | MaskingTest |
| `SearchK4` | 51 | MaskingTest |
| `SearchK3TwoRand` | 69 | Slow2 |
| `SearchK3` | 92 | Slow2 |
| `SearchK2` | 135 | Slow2 |
| `SearchK4NoRand` | 152 | Slow2 |
| `SearchK4NoRand1` | 153 | Slow2 |
| `SearchK4NoRand2` | 153 | Slow2 |
| `SearchK4NoRand3` | 151 | Slow2 |

I built all eleven by name. Lake reused the compiled modules. The engine
build had 2573 jobs and each other build had 2575. I built
`MaskingTest.Review.X1.Trust` by name and elaborated the separate group's
imports with `lake env lean MaskingTest/Slow2.lean` against the existing
compiled modules. I did not rebuild the full separate group or repeat the
B3 timings. The B3 search results and guards are compiled evaluations.
The width-four search without fresh words needs all four partitions.
The beam search is heuristic and supplies no lower bound.

## Additions to the overlap table

Names are relative to `Masking`. A scratch proof is a local kernel check
outside the audit. Inspection compares the Lean statements. The comparisons are D.

### Upper bounds in the word model

`A2BCircuit k` has one input and one output port, each with two shares.
`IsSecureA2B` requires valid outputs, correctness from addition to XOR for
every input and tape, and order-one probing security with additive inputs.
`a2bGateComplexity` minimizes all word gates with arbitrary randomness.

| Directions | Declarations | Scope and costs | Check |
| --- | --- | --- | --- |
| B3, C2b | `ksA2B_buildOk`, `ksA2B_implements`, `ksA2B_isProbingSecure`, `ksA2B_size`, `ksA2B_randCount` | All widths. Three fresh words and `28 * ksRounds k - 3` gates. The failure of NI in `ksA2B_not_isNI` for k ≥ 2 leaves the probing result intact. | Library proof below |
| B3, B4 | `goubinA2BOneRand_buildOk`, `goubinA2BOneRand_implements`, `goubinA2BOneRand_isSNI`, `goubinA2BOneRand_size`, `goubinA2BOneRand_randCount` | All widths. One word. Ten gates at zero, `5 * k + 5` for k ≥ 1. SNI gives NI and `addEncoding_isPrivate` gives probing security. Direct wires, the four-gate witness and the shortened loop cover all widths more cheaply. | Scratch for admissibility and size at zero. Inspection of the positive-width formula. |
| B3, C2a | `cgvA2B_buildOk`, `cgvA2B_implements`, `cgvA2B_isSNI`, `cgvA2B_size`, `cgvA2BGates_eq` | At two shares the same implication applies. The ripple circuit costs 17 gates at zero and `12 * k + 5` at positive width. | Scratch for admissibility and size at zero. Inspection of the formula. |
| B3, X3 | `A2BCostAlt.circuit`, `A2BCostAlt.wellFormed`, `A2BCostAlt.implements_iff`, `A2BCostAlt.isProbingSecure`, `A2BCostAlt.size` | The parallel family qualifies exactly when `k ≤ 2 + m * 2 ^ e`. It uses one fresh word and `13 + 16*e + 5*m` gates. | Scratch for the equivalence. Inspection of size. |
| B3, X3 | `A2BCostAlt.Reuse.circuit`, `A2BCostAlt.Reuse.buildOk`, `A2BCostAlt.Reuse.implements_iff`, `A2BCostAlt.Reuse.isProbingSecure`, `A2BCostAlt.Reuse.size`, `A2BCostAlt.Reuse.cost` | The same exact coverage condition holds with shared products and one fresh word. The cost is 9 for m = 0, `13 + 5*m` for m > 0 and e = 0, and `10 + 16*e + 5*m` otherwise. | Scratch for the equivalence. Inspection of size. |
| B3, X3 | `A2BCostAlt.conversion_secure`, `A2BCostAlt.conversion_size`, `A2BCostAlt.Reuse.conversion_secure`, `A2BCostAlt.Reuse.conversion_size`, `A2BCostAlt.fast_spec`, `A2BCostAlt.reuse_spec`, `A2BCostAlt.Serial.forward_spec`, `A2BCostAlt.Serial.forward_secure` | The selected conversions qualify at every width with costs `A2BCostAlt.gates k` and `A2BCostAlt.Reuse.gates k`. The wrappers `A2BCostAlt.fast` and `A2BCostAlt.reuse` use those costs from width two. Below width two they forward both inputs at zero cost. Forwarding fails for k ≥ 2 at inputs 1,1. | Library proofs below. Scratch for forwarding through width one. |
| B3, X3 | `A2BCostAlt.lowCircuit_spec`, `A2BCostAlt.implements_iff`, `A2BCostAlt.Serial.low_secure`, `A2BCostAlt.Serial.low_cost`, `A2BCostAlt.Serial.secure`, `A2BCostAlt.Serial.size` | `A2BCostAlt.lowCircuit w k` costs `A2BCostAlt.gates w`. Full conversion requires the coverage condition with the parameters selected at w. For m < k, `A2BCostAlt.Serial.low k m` costs `5 + 14*m` and returns m + 1 low bits. It qualifies at m + 1 = k. Otherwise secret `2^(m+1)` decodes to zero. The full serial circuit qualifies for all k at `3 + 14*(k-1)`. | Inspection of the restrictions. Scratch for full width and serial admissibility. |

### Lower bounds and minima

| Directions | Declarations | Implication and limits | Check |
| --- | --- | --- | --- |
| B3, X3 | `three_le_a2bGateComplexity`, `A2BCostAlt.restrictedCost_bounds`, `Joined.restrictedCost_bounds` | For k ≥ 2 the lower bound of three word gates carries over to the restricted minimum. Excluding negation, addition and subtraction shrinks the admissible set. A restricted upper bound transfers to the full minimum. A restricted lower bound gives no such implication. | Library proof of the comparison |
| B3, X3 | `le_two_pow_andOrCount`, `arithCount_pos_of_lt`, `IsSecureA2B.necessary`, `A2BCostAlt.shift_lower_bound`, `A2BCostAlt.size_lower_bound` | Without arithmetic, correctness forces at least `Nat.clog 2 k` word AND or OR gates and as many shifts. Neither gate count bounds the other. Either implies the size bound and thus the arithmetic condition for `2 ^ c.size < k`. The necessary conditions also require symbols outside two affine lists at k ≥ 2. Those two lists of rejected operations overlap. | Inspection of the predicates. Joint bound below. |
| B3, X3 | `a2bGateComplexity_le_iff`, `A2BCostAlt.optimal`, `A2BCostAlt.Reuse.optimal`, `A2BCostAlt.Reuse.gates_le_original`, `A2BCostAlt.probingComplexity_le` | Optimality concerns each parameterized family of correct circuits. The selected secure witnesses bound the full minimum from above. Family minimality supplies no lower bound for other programs. At width two the nine gates of `A2BCostAlt.reuse_two` exceed the four of `a2bGateComplexity_two_le`. | Inspection of domains and theorem statements |
| B3, A2 | `three_le_a2bGateComplexity`, `le_two_pow_andOrCount`, `le_andCount_of_a2b` | A2 uses `boolSignature`, ports indexed by `Fin 1 × Fin k`, at least two input shares and correctness after `Gadget.packWords`. It charges bit ANDs only and gives k − 1 without a security premise. B3 charges all word gates for secure circuits, or word AND and OR operations under the arithmetic restriction. Neither model supplies a cost-preserving translation. | Inspection |
| B3, A2, X3, round 1 | `Joined.minCost_of_keepsSecond`, `Joined.ksA2B_bitCost`, `Joined.fast_bitCost`, `Joined.reuse_bitCost`, `Joined.ksA2B_wordAnd_lt_bitBound`, `shortA2B_output`, `goubinA2B_output` | Matching both shares of a correct converter retaining the second input costs exactly k − 1 bit ANDs. The bit wires have no security requirement. This applies also to the shortened loop at k ≥ 3. At k = 64 the prefix circuit has 46 word ANDs versus 63 bit ANDs. A word witness does not determine the cost of secure bit wires. | Library for the three round 1 examples. Scratch proof for the shortened loop. |

### Degree helpers

The first column is relative to `Masking.A2BCost`. The second is relative
to `Masking` in A2. These comparisons identify the common statements for
shared proofs. All six comparisons have scratch kernel checks.

| B3 | A2 | Relation |
| --- | --- | --- |
| `HasXorDegreeLE.xor` | `HasXorDegreeLE.xor` | Same degree d on both inputs and the result. |
| `hasXorDegreeLE_const` | `hasXorDegreeLE_const` | Same arbitrary natural bound and constant. |
| `hasXorDegreeLE_succ_iff` | `hasXorDegreeLE_succ_iff` | Same equivalence with implicit d. |
| `xorDerivs_append_singleton` | `xorDerivs_concat` | Identical list equation. The last direction acts first. |
| `hasXorDegreeLE_and` | `HasXorDegreeLE.and` | B3 names the sum n and requires `d₁ + d₂ = n`. Substitution gives A2. Taking n equal to the sum gives the converse. |
| `xorDeriv_and_shifted` | `xorDeriv_and` | Both compute the same derivative. Expanding `g (x ^^^ a)` as `xorDeriv a g x ^^^ g x` and distributing AND gives A2's three terms. The right sides agree by transitivity. |

### Randomness

| Directions | Declarations | Scope | Check |
| --- | --- | --- | --- |
| B3, X3 | `IsSecureA2B.reduce_randomness`, `isSecureA2B_a2bTwoBitNoRand`, `a2bTwoBitNoRand_size`, `A2BCostAlt.Serial.randomness_minimum`, `A2BCostAlt.Serial.randCount`, `A2BCostAlt.Serial.size` | At k ≥ 2 a g-gate secure circuit admits a replacement of the same size using at most g − 1 fresh words. The zero-word serial witness gives a minimum randomness cost of zero at all widths with its own gate budget. At width two B3 uses six gates without coins and the serial circuit uses 17. Neither theorem gives the minimum gate count without coins. | Inspection of kernel proofs |
| B3, B1, X4 | `isSecureA2B_a2bTwoBitNoRand`, `RandomFreeB2A.wordB2A_isRandomFree`, `RandomFreeB2A.wordB2ATwo_isRandomFree`, `RandomFreeB2A.bitB2A_isRandomFree`, `RandomFreeB2AAlt.wordCircuit_randCount`, `RandomFreeB2AAlt.wordCircuit_implements`, `RandomFreeB2AAlt.wordCircuit_isProbingSecure` | B1 and X4 start with XOR shares and decode outputs by addition. Their zero-randomness word results hold at every width. B1 also gives a bit circuit. Reversing the encodings changes correctness and the input sampling law. The witnesses for either direction alone give no conversion or gate bound in the reverse direction. | Inspection |

## Joined theorems

The fourteen declarations in `Masking.Explore.Joined3` are kernel proofs (D).
Names in this table are relative to `Masking.Joined`. Write R for
`ksRounds k`, which equals `max (Nat.clog 2 (k - 1)) 1`.

| Name | Result and proof |
| --- | --- |
| `isSecureA2B_ksA2B`, `a2bGateComplexity_le_ks` | For all k the prefix circuit passes the builder, implements identity between the decoders and protects against one probe. Its size bounds the minimum by 28R − 3. Subtraction precedes the cast to extended naturals. |
| `a2bGateComplexity_le_min`, `ksA2B_size_lt_shortBound_iff` | For k ≥ 3 take the smaller of 5k + 3 and 28R − 3. The second is strictly smaller exactly for k ≥ 27. The kernel checks widths below 27. Above that range use R ≤ 5 or the lower endpoint of the interval for R and induction on R − 1. |
| `a2bGateComplexity_natCast_toNat`, `a2bGateComplexity_isBigOAtTop` | The finite prefix bound excludes infinity. The natural value casts back to the exact minimum. Its pointwise comparison with the prefix size and `ksA2B_size_isBigOAtTop` give an O(log k) upper bound. |
| `isSecureA2B_fast`, `a2bGateComplexity_le_fast`, `isSecureA2B_reuse`, `a2bGateComplexity_le_reuse` | The X3 predicate agrees by definition. Both sizes are zero below width two. From width two the bounds are `A2BCostAlt.gates k` and `A2BCostAlt.Reuse.gates k`. At width 32 these are 81 and 78. The shortened loop uses 163 and the prefix circuit uses 137. |
| `reuse_le_min`, `a2bGateComplexity_bounds` | For k ≥ 3 shared products cost at most the smaller bound. Use `Reuse.gates_le_original`, `linear` and `logarithmic` in X3. At width three check directly. For k ≥ 4 use R ≥ 2 and 18 + 16R ≤ 28R − 3. At width two use B3's four gates. |
| `two_mul_clog_le_size`, `restrictedCost_bounds` | For every correct two-share word circuit without arithmetic, add the two ceiling logarithms using `A2BCost.countOps_add_le`. At each k the restricted minimum is at least the maximum of the full minimum and twice `Nat.clog 2 k`. The shared-product circuit supplies the upper bound. |

### Decisions in MaskingTest.Tools.FastCheck.Cross2

The named build passed with 4285 jobs. Lake reported 25 seconds for this
module. Each `#time` below measures a synchronous kernel proof in milliseconds.
Each proof applies `fastIsProbingSecure_iff` with `addEncoding 2 (BitVec k)`
at order one and uses `decide +kernel`. The negative example computes the
sum and zero, so its first output gives the secret.

| Circuit | Width | One-probe secure | Check | ms |
| --- | ---: | --- | --- | ---: |
| `a2bTwoBit.circuit 2` | 2 | Yes | Kernel proof | 517 |
| `a2bTwoBitNoRand.circuit 2` | 2 | Yes | Kernel proof | 220 |
| Local `sumZero.circuit 2` | 2 | No | Kernel proof | 51 |
| `shortA2B 3` | 3 | Yes | Kernel proof | 23922 |

## Changes that the base files need

| Location | Evidence | Exact replacement |
| --- | --- | --- |
| `docs/research/05-candidate-directions.md`, §3.3, last sentence of Known | Constants cost a gate. For k = 2 a one-gate solution must combine both shares because the XOR of the four sums on {0,1}² is 2. Its other output must be a share, since a fresh coin can vary independently. On inputs 1,1 the gate must return 3. Each available binary operation gives 0, 1 or 2. | A growing lower bound must use security. With a charged constant gate, `add` and `const 0` give a correct two-gate conversion without probing security. |
| `MaskingTest/Security.lean:39` | D's update follows from `goubinB2A_isPINI_iff_order` and `IsPINI.isNI`, including width zero. | `-- At widths zero and one, goubinB2A satisfies NI at every order.` |

The current `Masking/Gadgets/Goubin.lean` gives the width-zero count by
natural subtraction. `Masking/Circuit/Basis.lean` describes symbol lists
and mentions complement. `Masking/Complexity/Measures.lean` charges symbols
outside those lists. Research note 02 §5 distinguishes forwarded shares
from the decoded sum. Those texts already cover the other B3 points.

## Not done and open points

* `A2BConstantCostQuestion` and `UniformA2BQuestion` remain open. The implication
  from one valid text to bounded cost is proved. A width-independent upper
  bound and an unbounded lower bound on the full basis are **not proved**.
* The kernel gives zero for k ≤ 1 and a lower bound of three for every
  k ≥ 2. The best upper bound among the compared circuits is four at
  k = 2 and `A2BCostAlt.Reuse.gates k` at k ≥ 3. In particular this gives
  18 and 23 at widths three and four. The growing lower bound above requires
  the exclusion of arithmetic gates.
* At width two the exact minimum of four over all budgets and six without
  randomness are **not proved** in the kernel. The lower bound of four at
  widths three and four also uses compiled searches and the layout and
  padding arguments in B3. No exact minimum follows at these widths.
* I left the shared degree helpers and base files unchanged. The full
  `Slow2` build was outside this round's checks because all B3 modules were current.

## Sources

* V. The local integration report, README, module lists, audit program,
  research README and Important helpers in `docs/proofs/REPORT.md`. The
  relevant passages are research note 02 §5 and note 05 §3.3.
* V. Results and Notes for the coordinator in `docs/directions/B3.md`,
  `docs/reviews/B3.md`, the merged-tree update in `docs/directions/D.md`,
  the statements and proofs cited in the tables and technical additions,
  and the local build, inventory and audit outputs. The B3 module times
  come from the coordinator.
* D. The comparisons, joint proofs, decision checks and counts in this round.
* M. No literature claims from memory.

## How to check

Run each command separately. The scratch files are local to this worktree.

```text
lake build Masking.Explore.Joined3
lake build Masking
lake build MaskingTest.Tools.FastCheck.Cross2
lake build Masking MaskingTest audit
lake exe audit
lake exe audit --sorry
lake exe audit --list
lake build MaskingTest.Review.X1.Trust
lake env lean MaskingTest/Slow2.lean
lake env lean .scratch/Overlap3.lean
lake env lean .scratch/ReadmeNames.lean
lake env lean .scratch/Readme3.lean
lake env lean .scratch/Inventory3.lean
lake env lean .scratch/Names3.lean
lake env lean .scratch/Quotes3.lean
git diff --check
```

For each B3 row, substitute its module name in
`lake build MaskingTest.Explore.A2BCost.NAME`. The direct elaboration of
the separate group requires its compiled imports. The inventory counts
theorem constants by defining module, privacy and source range. The name
check uses the imports of §14.1 of the technical report. It runs `#check`
for each selected declaration and `#print axioms` for each selected theorem.
The last scratch file uses Lean's declaration ranges and command parser.
It matched the 42 new theorem headers and 13 definitions against the
technical report. All 42 source paths matched the index. Each of these
theorems depends on exactly the three permitted axioms.

## Deviations from the rules

None. The new declarations use the default resource limits.
