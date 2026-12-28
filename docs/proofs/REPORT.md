# Masking proofs

## Build and audit

Both proof passes are complete. The first pass proved 252 of the 257 original statements.
The second pass proved the remaining five. The original definitions and theorem statements are unchanged.

`lake build Masking MaskingTest audit` passed. Both `lake exe audit` and
`lake exe audit --sorry` returned exit code 0. The audit checks the transitive
axiom dependencies of all imported constants defined in modules with root
`Masking`, including private and generated constants.

```text
declarations examined: 1806
declarations that use sorry: 0
declarations that use other axioms: 0
result: the library obeys the trust policy
```

## Supporting modules

* `Masking/Circuit/Execution.lean` proves rules for executing builders and reading their results.
* `Masking/Gadgets/BCZSimulation.lean` defines requests for input data and proves how to combine two recursive simulations.

## Important helpers

The names below include private lemmas in their source files.

* `count_eq_sum`, `xorDerivs_periods` and `borrow_eq_carry_sub` support the counting, degree and borrow proofs.
* `BuildM.mapM_ids` tracks consecutive gates. `BuildM.foldlM_inv` preserves a property of a processed prefix.
* `Word.Step` records costs and preserves existing wire values. `Word.run_emitL` and `Word.run_mapM` give values for new wires. `Word.output_list` connects the builder to gadget outputs.
* `Encoding.isPrivate_of_shift` and `xorSharingEquiv` relate sharings of different secrets.
* `SameDist.exists_equiv` and `sameDist_of_equiv` match samples by a bijection. `sameDist_pi` combines independent observations.
* `Simulatable.joint_sharing`, `Simulatable.comp_obs` and `Simulatable.par_obs` prove simulation under sharing and composition.
* `isSNI_one_of_wire` and `isProbingSecure_one_of_wire` reduce first-order security to facts about individual wires.
* `isThetaAtTop_two_pow_of_eventual_closed_form` proves exponential growth from an eventual closed form with a positive leading coefficient.
* `sharewise_run` covers XOR and addition. `run_maskPair`, `refresh_run` and `FullRefresh.full_run` describe refresh loops.
* At positive share counts, `refreshEquiv` matches random inputs with all sharings of a fixed secret. `FullRefresh.Chain.xor_eq` proves that each complete refresh preserves the secret. `FullRefresh.Chain.couple` matches observations by changing the masks at pairs that touch a free position.
* `ISW.run_pairs`, `ISW.run_rows` and `ISW.matrix_value` connect the table of masked products to the output shares.
* `ISW.coupling` constructs a mask shift. `ISW.shiftEquiv` turns the shift into a permutation. `ISW.trace_pairs`, `ISW.trace_rows` and `ISW.trace_body` account for the wires. `ISW.sni_of_tags` proves strong non-interference for positive share counts.
* `Values.gate` tracks the values of a fixed program. `safe_of_pair` and `safe_refresh` transfer distribution equalities to Goubin circuits.
* `triangular_bij`, `loopA2B_run` and `bodyA2B_run` track the carry loop and prove security for each intermediate value.
* `BCZ.run_refreshFirst`, `BCZ.run_psis` and `BCZ.run_merge` prove the identities for one recursive step. `BCZ.run_cm` and `BCZ.run_body` propagate the costs and values to the complete circuit.
* `BCZ.couple` and `BCZ.simulation_step` combine the simulations of two recursive calls. `BCZ.select_local` classifies the probes before recursion. `BCZ.simulate` proves the induction. `BCZ.secure_ids` and `BCZ.secure_top` transfer the result to the circuit.

## Second pass

The Lean kernel checked the following five theorems.

| Theorem in `Masking` | Order | Parameters |
| --- | --- | --- |
| `xorGadget_not_isSNI` | 1 | At least one share and positive width |
| `refreshMasks_three_not_isSNI` | 2 | Three shares and positive width |
| `goubinB2A_not_isNI` | 1 | Two shares and at least two bits |
| `domAnd_not_isPINI` | 1 | Two Boolean shares |
| `iswMul_not_isPINI` | 1 | At least two shares and positive width |

The proofs use the following private helpers.

* In all three gadget files, `exists_rand_of_simulatable` assumes agreement on the simulator inputs. Each tape for one input has a matching tape for the other with the same probed values.
* In all three files, `not_mem_or_of_card_le_one` excludes two distinct elements from a set of size at most one.
* `Masking/Gadgets/Linear.lean` contains `one_ne_zero_word`, `refreshMasks_first_mask`, `not_isSNI_two_of_mask` and `refreshMasks_not_isSNI_two`. The last lemma covers `n + 2` shares at positive width and order two. The public theorem uses three shares.
* `Masking/Gadgets/Mult.lean` contains `not_isPINI_of_cross` and `iswMul_cross_wire`.
