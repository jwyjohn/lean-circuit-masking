# Round 1 integration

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
