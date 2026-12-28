# Index of the main theorems

The [report](report.md) cites results from a library of **2,562 public theorems with source positions**. This index gives 512 of them and 20 kernel proofs from the tests. Its 549 rows refer to 532 distinct theorems. Section 1 repeats 17 entries for quick reference.

Library names and paths are relative to `Masking` and `Masking/`. Test rows use full names and repository paths. Each row states the result in words. The linked report gives source excerpts and proof arguments. The source gives all type class parameters. In particular, finite experiments use the relevant finiteness and equality instances. Interpreting a masked circuit as a gadget requires an inhabited value type.

Here `n` usually counts shares, `k` counts bits and `t` is the order. Subtraction of natural numbers truncates at zero. In sections on chunked conversions, `n` counts chunks.

## Count and selection

A scratch file imported `Masking` and `Lean` and iterated over the environment. It kept constants whose defining module has root `Masking` and whose kind is `Lean.ConstantInfo.thmInfo`. Of 7,919 such constants, 4,458 had nonprivate names. Requiring a source range from `Lean.findDeclarationRanges?` left 2,562. None of these names was internal. Section 10 of the report explains the wider audit of 10,989 constants.

Sections 2 through 15 cover the foundation, base circuits and composition rules. Sections 16 through 27 select bounds, equivalences, counterexamples, constructions, verified decisions and results connecting the modules. Section 28 lists kernel proofs from the conversion search and the two reviews. Compiled searches and timings have no rows.

## Axioms

The round 3 checks ran `lake env lean .scratch/Inventory3.lean` for the count and `lake env lean .scratch/Names3.lean` for the names, source modules and axioms. The latter issued `#check` for each selected declaration and `#print axioms` for each theorem with a public name and a source position in the imported project modules. It covered all 2,562 library theorems and 75 imported test theorems on 2026-12-28. Section 14.1 of the report gives the imports. The four anonymous Cross2 examples have no index rows.

| Code | Axioms | Library entries | Test entries |
| --- | --- | ---: | ---: |
| PCQ | `propext`, `Classical.choice`, `Quot.sound` | 492 | 19 |
| PC | `propext`, `Classical.choice` | 5 | 0 |
| PQ | `propext`, `Quot.sound` | 4 | 0 |
| P | `propext` | 3 | 0 |
| none | No axioms | 8 | 1 |

The counts use distinct names. Every listed dependency is permitted by the library policy.

## 1. Main results

These rows are a selection. They occur again in the sections below.

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `simulatable_iff_exists_simulator` | `Security/Simulatable.lean` | For an inhabited type `V`: an observation is simulatable from `S` if and only if a simulator gives the same distribution. The simulator gets only the shares in `S` and a random value of the type `R` of the gadget. | PCQ |
| `IsNI.isProbingSecure` | `Security/Relations.lean` | NI for `t` and an encoding that is private for `t` give probing security for `t`. | PCQ |
| `IsSNI.isNI` | `Security/Relations.lean` | SNI for `t` gives NI for `t`. | PCQ |
| `IsPINI.isNI` | `Security/Relations.lean` | For finite output ports, PINI for `t` gives NI for `t`. | PCQ |
| `IsNI.comp` | `Security/Composition.lean` | The sequential composition of two NI gadgets through exactly one sharing (`[Unique κ]`) is NI. | PCQ |
| `IsSNI.comp` | `Security/Composition.lean` | The sequential composition of two SNI gadgets through exactly one sharing (`[Unique κ]`) is SNI. | PCQ |
| `IsNI.comp_refresh` | `Security/Composition.lean` | If `G` has two input sharings and is NI for `t`, and `Rf` is SNI for `t`, then `G` on `x` and on the output of `Rf` on `x` is NI for `t`. The theorem does not need that `Rf` keeps the secret. | PCQ |
| `IsPINI.comp` | `Security/Composition.lean` | The composition of two PINI gadgets through any finite number of sharings is PINI. | PCQ |
| `goubinPhi_isXorAffine` | `Gadgets/Goubin.lean` | For each `k` and each `x`, the function `r ↦ (x ⊕ r) - r` is affine over `GF(2)`. | PCQ |
| `goubinB2A_isProbingSecure` | `Gadgets/Goubin.lean` | The B2A conversion of Goubin is probing secure for the order 1, for each `k`. | PCQ |
| `goubinB2A_not_isNI` | `Gadgets/Goubin.lean` | The B2A conversion of Goubin is not NI for the order 1, for `2 ≤ k`. | PCQ |
| `goubinA2B_isProbingSecure` | `Gadgets/Goubin.lean` | The A2B conversion of Goubin is probing secure for the order 1, for each `k`. | PCQ |
| `goubinSNI_isSNI` | `Gadgets/Goubin.lean` | The variant with two random words is SNI for the order 1, for each `k`. | PCQ |
| `fullRefresh_isSNI` | `Gadgets/Linear.lean` | The full refresh is SNI for the order `n - 1`, for each `n` and `k`. | PCQ |
| `iswMul_isSNI` | `Gadgets/Mult.lean` | The ISW multiplication is SNI for the order `n - 1`, for each `n` and `k`. | PCQ |
| `bczB2A_implements` | `Gadgets/HighOrderB2A.lean` | The high-order B2A conversion keeps the secret, for `1 ≤ n` and each `k`. | PCQ |
| `bczB2A_isSNI` | `Gadgets/HighOrderB2A.lean` | The high-order B2A conversion is SNI for the order `n - 1`, for `1 ≤ n` and each `k`. | PCQ |

## 2. Counting semantics

File: `Foundations/Count.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `sum_count` | The sum of all counts is the size of the sample space. | PCQ |
| `count_eq_zero_iff` | A count is zero if and only if the function does not reach the value. | PCQ |
| `count_comp_equiv` | A bijection of the sample space does not change a count. | PCQ |
| `count_bind` | The count of a two-stage experiment is a sum of products of counts. | PCQ |
| `SameDist.refl` | `SameDist` is reflexive. | PCQ |
| `SameDist.symm` | `SameDist` is symmetric. | PCQ |
| `SameDist.trans` | `SameDist` is transitive if the middle sample space is not empty. | PCQ |
| `sameDist_iff_count_eq` | On one sample space that is not empty, `SameDist` is equality of all counts. | PCQ |
| `SameDist.comp` | A function of the results keeps `SameDist`. | PCQ |
| `sameDist_comp_equiv` | A bijection of the sample space keeps the distribution. | PCQ |
| `SameDist.bind` | Two-stage experiments with equal first stages and one second stage have equal distributions. | PCQ |
| `sameDist_bind_congr` | Two-stage experiments with one first stage and equal second stages have equal distributions. | PCQ |
| `IsUniform.sameDist` | Two uniform functions into one type have the same distribution. | PCQ |
| `isUniform_of_bijective` | A bijection is uniform. | PCQ |
| `IsUniform.comp_bijective` | A bijection after a uniform function is uniform. | PCQ |
| `isUniform_add_left` | In a finite group, `r ↦ x + r` is uniform. | PCQ |
| `isUniform_xor_left` | On words, `r ↦ x ⊕ r` is uniform. | PCQ |
| `sameDist_add_mask` | A uniform mask hides a function of independent randomness, also when the adversary sees this randomness. | PCQ |

## 3. XOR-affine functions

File: `Foundations/XorAffine.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `isXorAffine_iff_xorDefect_eq_zero` | A function is XOR-affine if and only if its defect is zero for each pair. | PCQ |
| `isXorAffine_iff_isXorLinear_xor_const` | A function `f` is XOR-affine if and only if `x ↦ f x ⊕ f 0` is XOR-linear. | PCQ |
| `isXorAffine_iff_second_deriv_eq_zero` | A function is XOR-affine if and only if all second derivatives are zero. | PCQ |
| `isXorAffine_iff_hasXorDegreeLE_one` | XOR-affine is the same as algebraic degree at most one. | PCQ |
| `HasXorDegreeLE.mono` | A degree bound `d` gives each larger bound. | PCQ |
| `HasXorDegreeLE.xorDeriv` | If `f` has degree at most `d + 1`, each derivative of `f` has degree at most `d`. | PCQ |
| `hasXorDegreeLE_width` | Each function on `k` bits has degree at most `k`. | PCQ |
| `IsXorAffine.xor` | The XOR of two XOR-affine functions is XOR-affine. | PCQ |
| `IsXorAffine.comp` | The composition of two XOR-affine functions is XOR-affine. | PCQ |
| `isXorAffine_iff_bits` | A function is XOR-affine if and only if each output bit is XOR-affine. | PCQ |
| `isXorAffine_add_const_of_le_two` | For `k ≤ 2`, the addition of a constant is XOR-affine. | PCQ |
| `not_isXorAffine_add_one` | For `3 ≤ k`, the increment is not XOR-affine. | PCQ |

## 4. Carry chains and borrow chains

File: `Foundations/Borrow.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `borrow_zero` | The first borrow is `false`. | PC |
| `borrow_succ` | The recurrence of the borrow chain. | PC |
| `getLsbD_add_eq_carry` | For `i < w`, bit `i` of a sum is the XOR of the two bits and the carry. | PCQ |
| `carry_succ_eq_majority` | The next carry is the majority of the two bits and the carry. | PCQ |
| `borrow_eq_carry_sub` | For `i ≤ w`, the borrow of `x - y` is the carry of `(x - y) + y`. | PCQ |
| `getLsbD_sub_eq_borrow` | For `i < w`, bit `i` of a difference is the XOR of the two bits and the borrow. | PCQ |
| `borrow_xor_self_succ` | For `(x ⊕ r) - r`, bit `x_i` selects `r_i` or the current borrow as the next borrow. | PCQ |
| `borrow_xor_self_affine` | Each borrow bit of `(x ⊕ r) - r` is affine in `r`. | PCQ |
| `carry_xor_self_succ` | For `(x ⊕ r) + r`, bit `x_i` selects the current carry or `r_i` as the next carry. | PCQ |

## 5. Circuits and the builder

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `resolve_isSome_iff` | `Circuit/Builder.lean` | An identifier refers to a wire if and only if it is less than the number of inputs and gates. | PCQ |
| `emit_size_of_wellFormed` | `Circuit/Builder.lean` | With valid arguments, `emit` adds one gate, keeps `ok`, and gives the next identifier. | PCQ |
| `emit_trace_old` | `Circuit/Builder.lean` | A new gate does not change the value of an existing wire. | PCQ |
| `emit_trace_new` | `Circuit/Builder.lean` | With valid arguments, the new wire has the value of the operation on its arguments. | PCQ |
| `MaskedCircuit.toGadget_wire_some` | `Circuit/Masked.lean` | The value of a program wire in the gadget is its value in the program. | PCQ |
| `MaskedCircuit.wellFormed_of_buildOk` | `Circuit/Masked.lean` | A builder program that passes the check gives a well-formed circuit. | PCQ |
| `MaskedCircuit.complete_build` | `Circuit/Masked.lean` | Each share and each random value of a built circuit is a circuit input. | PCQ |
| `BuildM.mapM_ids` | `Circuit/Execution.lean` | A loop that emits one gate per element and returns each new gate's identifier produces consecutive identifiers. | PQ |
| `BuildM.foldlM_inv` | `Circuit/Execution.lean` | An invariant that each loop step keeps holds after the loop. | P |
| `Word.run_emit` | `Circuit/Execution.lean` | If all arguments refer to existing wires, `emit` returns the next identifier, adds one gate and no random value, and the new wire has the value of the operation on its arguments. | PCQ |
| `Word.run_mapM` | `Circuit/Execution.lean` | If each call in a loop adds `g` gates (`d` of them without the flag `IsXorAffine`), uses no new random value, and returns a valid identifier with the value `v x a`, the loop adds `g` and `d` for each element, uses no new random value, and returns valid identifiers with the values `v x a`. | PCQ |
| `Word.wire_val` | `Circuit/Execution.lean` | For a circuit with one output sharing: the value of a wire of the built circuit is its value in the final builder state. | PCQ |
| `Word.output_list` | `Circuit/Execution.lean` | For a circuit with one output sharing: if the program returns one list with the number of identifiers that the circuit declares, the output shares are the values of these identifiers. | PCQ |

## 6. Encodings and gadgets

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `Encoding.IsPrivate.mono` | `Security/Encoding.lean` | Privacy for `t` gives privacy for each `t' ≤ t`. | PCQ |
| `Encoding.isPrivate_of_shift` | `Security/Encoding.lean` | Let one function `shift s s'` for each pair of secrets change the secret from `s` to `s'`, at each share position, and let `shift s' s` be its inverse. Then the encoding with `n + 1` shares is private for `n`. | PCQ |
| `card_sharing_xorEncoding` | `Security/Encoding.lean` | Each word has `(2 ^ k) ^ n` Boolean sharings with `n + 1` shares. | PCQ |
| `xorEncoding_isSurjective` | `Security/Encoding.lean` | Each word has a Boolean sharing with `n + 1` shares. | PCQ |
| `xorEncoding_isPrivate` | `Security/Encoding.lean` | Boolean masking of words with `n + 1` shares is private for `n`. | PCQ |
| `xorEncoding_not_isPrivate` | `Security/Encoding.lean` | For `0 < k`, Boolean masking with `n + 1` shares is not private for `n + 1`. | PCQ |
| `addEncoding_isPrivate` | `Security/Encoding.lean` | Additive masking with `n + 1` shares over a finite commutative group is private for `n`. | PCQ |
| `addEncoding_isSurjective` | `Security/Encoding.lean` | Each value has an additive sharing with `n + 1` shares. | PCQ |
| `boolEncoding_isPrivate` | `Security/Encoding.lean` | Boolean masking of bits with `n + 1` shares is private for `n`. | PCQ |
| `Gadget.output_comp` | `Security/Gadget.lean` | The outputs of a composition are the outputs of the second gadget on the outputs of the first gadget. | none |
| `Gadget.output_mapInputs` | `Security/Gadget.lean` | The output of `G.mapInputs f` on `x` is the output of `G` on `x ∘ f`, with the same randomness. | none |

## 7. Simulation

File: `Security/Simulatable.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `SameDist.exists_equiv` | Two functions on one sample space with the same distribution are equal after a permutation of the sample space. | PCQ |
| `sameDist_of_equiv` | A bijection that matches the results gives equal distributions. | PCQ |
| `Simulatable.mono` | More shares keep simulatability. | PCQ |
| `Simulatable.comp` | A function of a simulatable observation is simulatable. | PCQ |
| `simulatable_univ` | Each observation is simulatable from all shares. | PCQ |
| `simulatable_of_pointwise` | An observation that depends only on the shares in `S` and on the randomness is simulatable from `S`. | PCQ |
| `simulatable_empty_of_isUniform` | An observation that is uniform for each input is simulatable from no share. | PCQ |
| `simulatable_iff_exists_simulator` | For an inhabited type `V`: `Simulatable` is equivalent to the existence of a perfect simulator with randomness of the type `R`. | PCQ |
| `Simulatable.bind` | If the first observation is simulatable, returning it together with a function of it and a fresh independent tape is simulatable with the same shares. | PCQ |

## 8. Relations between the notions

File: `Security/Relations.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `IsNI.mono` | NI for `t` gives NI for each `t' ≤ t`. | PCQ |
| `IsSNI.mono` | SNI for `t` gives SNI for each `t' ≤ t`. | PCQ |
| `IsPINI.mono` | PINI for `t` gives PINI for each `t' ≤ t`. | PCQ |
| `IsProbingSecure.mono` | Probing security for `t` gives probing security for each `t' ≤ t`. | PCQ |
| `isNI_zero` | Each gadget is NI for the order 0. | PCQ |
| `isSNI_zero` | Each gadget is SNI for the order 0. | PCQ |
| `IsSNI.isNI` | SNI for `t` gives NI for `t`. | PCQ |
| `IsPINI.isNI` | For finite output ports, PINI for `t` gives NI for `t`. | PCQ |
| `Simulatable.joint_sharing` | If the encoding is private for `t`, the observation is simulatable from `S`, and `S i` has at most `t` shares for each input `i`, then the shares in `S` together with the observation have the same distribution for each secret. | PCQ |
| `IsNI.isProbingSecure` | NI for `t` and an encoding that is private for `t` give probing security for `t`. | PCQ |
| `IsSNI.isProbingSecure` | SNI for `t` and an encoding that is private for `t` give probing security for `t`. | PCQ |
| `IsSNI.simulatable_outputs` | At most `t` output shares of a gadget that is SNI for `t` are simulatable from no input share. | PCQ |
| `isSNI_one_of_wire` | If each wire needs at most one share of each input and each output wire needs none, the gadget is SNI for the order 1. | PCQ |
| `isProbingSecure_one_of_wire` | If the distribution of each wire is the same for all secrets, the gadget is probing secure for the order 1. | PCQ |
| `isNI_of_share_local` | If each wire uses at most one share of each input, the gadget is NI for each `t`. | PCQ |
| `isPINI_of_index_local` | If each wire uses one share index only, and output share `j` has the index `j`, the gadget is PINI for each `t`. | PCQ |
| `isPINI_wiring` | The gadget that has only input wires is PINI for each `t`. | PCQ |
| `isNI_wiring` | The gadget that has only input wires is NI for each `t`. | PCQ |

## 9. Composition

File: `Security/Composition.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `Simulatable.comp_obs` | A simulation of the second gadget and a simulation of the first gadget with the necessary middle shares give a simulation of the composition. | PCQ |
| `IsNI.comp` | NI after NI through exactly one sharing (`[Unique κ]`) is NI. | PCQ |
| `IsSNI.comp_isNI` | SNI after NI through exactly one sharing is SNI. | PCQ |
| `IsSNI.comp` | SNI after SNI through exactly one sharing is SNI. | PCQ |
| `IsNI.comp_isSNI_tight` | For NI after SNI through exactly one sharing, and probe sets `P₁` (first gadget) and `P₂` (second gadget) with `P₁.card + P₂.card ≤ t`, the simulation uses at most `P₁.card` shares of each input. | PCQ |
| `Simulatable.par_obs` | Two simulations give a simulation of the parallel composition. | PCQ |
| `IsNI.par` | NI is closed under parallel composition. | PCQ |
| `IsSNI.par` | SNI is closed under parallel composition. | PCQ |
| `IsPINI.par` | PINI is closed under parallel composition. | PCQ |
| `IsNI.comp_refresh` | If `G` has two input sharings and is NI for `t`, and `Rf` is SNI for `t`, then `G` on `x` and on the output of `Rf` on `x` is NI for `t`. | PCQ |
| `IsPINI.mapInputs` | PINI is closed under fan-out. | PCQ |
| `IsPINI.comapOutputs` | A selection of the outputs keeps PINI. | PCQ |
| `IsPINI.comp` | PINI is closed under sequential composition through any finite number of sharings. | PCQ |

## 10. Cost measures

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `countOps_le` | `Complexity/Measures.lean` | The number of selected gates is at most the number of gates. | none |
| `countOps_add_countOps_not` | `Complexity/Measures.lean` | The selected gates and the other gates together are all gates. | PCQ |
| `weightedSize_one` | `Complexity/Measures.lean` | With the cost 1 for each gate, the weighted size is the number of gates. | none |
| `weightedSize_indicator` | `Complexity/Measures.lean` | With an indicator cost, the weighted size is the number of selected gates. | none |
| `weightedSize_mono` | `Complexity/Measures.lean` | A larger cost function gives a larger or equal weighted size. | none |
| `weightedDepth_le_weightedSize` | `Complexity/Measures.lean` | The weighted depth is at most the weighted size. | PCQ |
| `evalTimed_ret` | `Complexity/Measures.lean` | Evaluation in the cost monad gives the usual result. | PCQ |
| `evalTimed_time` | `Complexity/Measures.lean` | The time in the cost monad is the weighted size. | PQ |
| `width_le` | `Complexity/Measures.lean` | The width is at most the number of wires. | PCQ |
| `liveCount_last` | `Complexity/Measures.lean` | After the last step, the number of live wires is the number of wires in the output set. | PCQ |
| `card_le_width` | `Complexity/Measures.lean` | The number of different output wires (the size of the output set) is at most the width. | PCQ |
| `width_mono` | `Complexity/Measures.lean` | If one output set is a subset of a second one, its width is at most the width for the second one. | PCQ |
| `isBigOAtTop_iff` | `Complexity/Asymptotics.lean` | The upper bound "big O" in terms of natural numbers. | PCQ |
| `isThetaAtTop_iff` | `Complexity/Asymptotics.lean` | Theta is a bound in the two directions. | PCQ |
| `not_isPolyBounded_two_pow` | `Complexity/Asymptotics.lean` | `2 ^ n` has no polynomial bound. | PCQ |
| `not_isPolyBounded_of_isThetaAtTop_two_pow` | `Complexity/Asymptotics.lean` | A function of the order `2 ^ n` has no polynomial bound. | PCQ |
| `isThetaAtTop_two_pow_of_eventual_closed_form` | `Complexity/Asymptotics.lean` | `T n + a * n + c = C * 2 ^ n` for `N ≤ n` with `0 < C` gives the order `2 ^ n`. | PCQ |
| `isThetaAtTop_two_pow_of_closed_form` | `Complexity/Asymptotics.lean` | The same for `1 ≤ n`. | PCQ |
| `KIndependent.kLinear` | `Complexity/Asymptotics.lean` | A cost that does not depend on `k` is at most linear in `k`. | P |
| `kIndependent_iff` | `Complexity/Asymptotics.lean` | A cost does not depend on `k` if and only if it is a function of `n` only. | none |
| `doubling_rec_unroll` | `Complexity/Recurrence.lean` | The solution of `T (n + 1) = 2 * T n + f n` as a sum. | PCQ |
| `doubling_rec_linear` | `Complexity/Recurrence.lean` | The closed form for a linear cost, from index 0. | PQ |
| `doubling_rec_linear_from` | `Complexity/Recurrence.lean` | The closed form for a linear cost, from an index `n₀`. | PQ |
| `linear_rec_quadratic` | `Complexity/Recurrence.lean` | The closed form of `T (n + 1) = T n + a * n + b`. | PCQ |
| `doubling_rec_lower` | `Complexity/Recurrence.lean` | A doubling recurrence is at least `2 ^ n * T 0`. | PCQ |
| `linear_rec_upper` | `Complexity/Recurrence.lean` | One recursive call and a linear cost give a quadratic upper bound. | PCQ |

## 11. Vocabulary for lower bounds

The general rules in `Complexity/LowerBound.lean` apply to the concrete minima in Sections 16, 24, 25 and 27.
Each complexity is the smallest cost of a well-formed circuit that is correct and has the notion. The circuit does not need to be `Complete`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `le_minCost_iff` | `b` is at most the smallest cost if and only if each good object has a cost of at least `b`. | PCQ |
| `minCost_le` | The smallest cost is at most the cost of each good object. | PCQ |
| `minCost_eq_top_iff` | The smallest cost is infinite if and only if no good object exists. | PCQ |
| `minCost_mono` | A stronger property has a larger or equal smallest cost. | PCQ |
| `exists_cost_eq_minCost` | If a good object exists, one good object has the smallest cost. | PCQ |
| `niComplexity_le_sniComplexity` | The NI complexity is at most the SNI complexity. | PCQ |
| `probingComplexity_le_niComplexity` | For an input encoding that is private for `t`, the probing complexity is at most the NI complexity. | PCQ |
| `niComplexity_mono` | The NI complexity does not decrease when the order increases. | PCQ |
| `sniComplexity_mono` | The SNI complexity does not decrease when the order increases. | PCQ |
| `probingComplexity_mono` | The probing complexity does not decrease when the order increases. | PCQ |
| `sniComplexity_le` | The cost of one well-formed and correct circuit that is SNI for `t` is an upper bound of the SNI complexity for `t`. | PCQ |

## 12. The conversions of Goubin

File: `Gadgets/Goubin.lean`. All circuits have two shares.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `getLsbD_goubinPhi` | For `i < k`, bit `i` of `(x ⊕ r) - r` is `x_i` XOR the borrow. | PCQ |
| `goubinPhi_isXorAffine` | For each `x`, the function `r ↦ (x ⊕ r) - r` is affine over `GF(2)`. | PCQ |
| `goubinPhi_xor` | `Φ x (r ⊕ s) = x ⊕ Φ x r ⊕ Φ x s`. | PCQ |
| `goubinPhi_foldr_xor` | The same identity for a list. The term `x` occurs when the length is even. | PCQ |
| `isXorAffine_xor_add` | For each `x`, the function `r ↦ (x ⊕ r) + r` is affine over `GF(2)`. | PCQ |
| `not_isXorAffine_goubinPhi_left` | For each `k ≥ 3`, some `r` makes `x ↦ goubinPhi x r` nonaffine. | PCQ |
| `goubinB2AFn_eq` | The B2A formula gives `(x' ⊕ r) - r`. | PCQ |
| `goubinB2A_buildOk` | The B2A program is valid. | PC |
| `goubinB2A_size` | The B2A circuit has 7 gates, for each `k`. | PCQ |
| `goubinB2A_xorNonlinearCount` | The B2A circuit has 2 gates without the flag `IsXorAffine`. | PCQ |
| `goubinB2A_output` | The output shares are `(x' ⊕ r) - r` and `r`. | PCQ |
| `goubinB2A_implements` | The B2A circuit keeps the secret, from a Boolean sharing to an arithmetic sharing. | PCQ |
| `goubinB2A_isProbingSecure` | The B2A circuit is probing secure for the order 1. | PCQ |
| `goubinB2A_not_isNI` | For `2 ≤ k`, the B2A circuit is not NI for the order 1. | PCQ |
| `add_eq_xor_goubinU` | For `k ≤ m + 1`, `A + r` is `A ⊕ r` XOR the result of `m` steps of the carry recursion. | PCQ |
| `goubinA2BLoop_eq` | The loop of the circuit computes the carry recursion with the mask `γ <<< 1`. | PCQ |
| `goubinA2BFn_eq` | The A2B formula gives `(A + r) ⊕ r`. | PCQ |
| `goubinA2B_buildOk` | The A2B program is valid. | PCQ |
| `goubinA2B_size` | For `1 ≤ k`, the A2B circuit has `5 * k + 5` gates. | PCQ |
| `goubinA2B_output` | The output shares are `(A + r) ⊕ r` and `r`. | PCQ |
| `goubinA2B_implements` | The A2B circuit keeps the secret, from an arithmetic sharing to a Boolean sharing. | PCQ |
| `goubinA2B_isProbingSecure` | The A2B circuit is probing secure for the order 1. | PCQ |
| `goubinSNI_buildOk` | The program of the SNI variant is valid. | PC |
| `goubinSNI_size` | The SNI variant has 9 gates. | PCQ |
| `goubinSNI_implements` | The SNI variant keeps the secret, from a Boolean sharing to an arithmetic sharing. | PCQ |
| `goubinSNI_isSNI` | The SNI variant is SNI for the order 1. | PCQ |

## 13. Share-wise gadgets and refresh gadgets

File: `Gadgets/Linear.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `xorGadget_buildOk` | The program of the share-wise XOR is valid. | PCQ |
| `xorGadget_size` | The share-wise XOR has `n` gates. | PCQ |
| `xorGadget_implements` | The share-wise XOR computes the XOR of the two secrets. | PCQ |
| `xorGadget_isNI` | The share-wise XOR is NI for each `n`, `k`, `t`. | PCQ |
| `xorGadget_isPINI` | The share-wise XOR is PINI for each `n`, `k`, `t`. | PCQ |
| `xorGadget_not_isSNI` | For `1 ≤ n` and `1 ≤ k`, the share-wise XOR is not SNI for the order 1. | PCQ |
| `addGadget_buildOk` | The program of the share-wise addition is valid. | PCQ |
| `addGadget_size` | The share-wise addition has `n` gates. | PCQ |
| `addGadget_implements` | The share-wise addition computes the sum of the two secrets modulo `2 ^ k`. | PCQ |
| `addGadget_isNI` | The share-wise addition is NI for each `n`, `k`, `t`. | PCQ |
| `addGadget_isPINI` | The share-wise addition is PINI for each `n`, `k`, `t`. | PCQ |
| `refreshMasks_buildOk` | The program of `RefreshMasks` is valid and uses `n - 1` random words. | PCQ |
| `refreshMasks_size` | `RefreshMasks` has `2 * (n - 1)` gates. | PCQ |
| `refreshMasks_implements` | `RefreshMasks` keeps the secret. | PCQ |
| `refreshMasks_isNI` | `RefreshMasks` is NI for each `n`, `k`, `t`. | PCQ |
| `refreshMasks_isPINI` | `RefreshMasks` is PINI for each `n`, `k`, `t`. | PCQ |
| `refreshMasks_outputs_simulatable` | At most `n - 1` output shares of `RefreshMasks` are simulatable from no input share. | PCQ |
| `refreshMasks_three_not_isSNI` | For `1 ≤ k`, `RefreshMasks` with three shares is not SNI for the order 2. | PCQ |
| `fullRefresh_buildOk` | The program of the full refresh is valid and uses `n * (n - 1) / 2` random words. | PCQ |
| `fullRefresh_size` | The full refresh has `n * (n - 1)` gates. | PCQ |
| `fullRefresh_implements` | The full refresh keeps the secret. | PCQ |
| `fullRefresh_isSNI` | The full refresh is SNI for the order `n - 1`, for each `n` and `k`. | PCQ |

## 14. Multiplication gadgets

File: `Gadgets/Mult.lean`.

| Name | Statement in words | Axioms |
| --- | --- | --- |
| `ISW.xorSum_matrix` | The sum of the matrix of masked products is the AND of the two secrets. | PCQ |
| `ISW.coupling` | Let `P` be a set of tags and `O` a set of output rows with `P.card + O.card < n`. If the inputs `x` and `y` agree on the shares `P.image (demand P u)` for each input `u`, one change of the masks satisfies `Safe` for each tag in `P` and makes the difference of each row in `O` zero. | PCQ |
| `ISW.sni_of_tags` | Let `0 < n` and let `f` be an allocation of the masks. The gadget is SNI for the order `n - 1` under two hypotheses: each wire has a tag such that `Safe` gives equal values of the wire on the two inputs, and each output difference is `xorSum (entryDiff x y q i)`. | PCQ |
| `iswMul_buildOk` | The program of the ISW multiplication is valid and uses `n * (n - 1) / 2` random words. | PCQ |
| `iswMul_size` | The number of gates plus `2 * n` is `3 * n * n`. | PCQ |
| `iswMul_xorNonlinearCount` | The circuit has `n * n` gates without the flag `IsXorAffine`. | PCQ |
| `iswMul_implements` | The circuit computes the bitwise AND of the two secrets. | PCQ |
| `iswMul_isSNI` | The circuit is SNI for the order `n - 1`, for each `n` and `k`. | PCQ |
| `iswMul_not_isPINI` | For `2 ≤ n` and `1 ≤ k`, the circuit is not PINI for the order 1. | PCQ |
| `domAnd_buildOk` | The program of the AND gadget is valid. | PC |
| `domAnd_size` | The AND gadget has 8 gates. | PCQ |
| `domAnd_andCount` | The AND gadget has 4 AND gates. | PCQ |
| `domAnd_implements` | The AND gadget computes the AND of the two secret bits. | PCQ |
| `domAnd_isSNI` | The AND gadget is SNI for the order 1. | PCQ |
| `domAnd_isProbingSecure` | The AND gadget is probing secure for the order 1. | PCQ |
| `domAnd_not_isPINI` | The AND gadget is not PINI for the order 1. | PCQ |

## 15. The high-order conversion of Bettale, Coron, and Zeitoun

The cost functions are functions of the library. Section 9.3 of the report gives the evidence for their sources. `C n` is a call of the program `bczCM`.
Section 8.13 of the report explains the numbers in the rows of `BCZ.couple` and `BCZ.simulation_step`.

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `bczOps_closed` | `Gadgets/HighOrderB2A.lean` | For `1 ≤ n`, `bczOps n + 6 * n + 13 = 10 * 2 ^ n`. | PCQ |
| `bczRand_closed` | `Gadgets/HighOrderB2A.lean` | For `1 ≤ n`, `bczRand n + n + 2 = 3 * 2 ^ (n - 1)`. | PCQ |
| `coronOps_closed` | `Gadgets/HighOrderB2A.lean` | For `2 ≤ n`, `coronOps n + 12 * n + 21 = 14 * 2 ^ n`. | PCQ |
| `coronRand_closed` | `Gadgets/HighOrderB2A.lean` | For `2 ≤ n`, `coronRand n + 3 * n + 4 = 3 * 2 ^ n`. | PCQ |
| `bczOps_le_coronOps` | `Gadgets/HighOrderB2A.lean` | For `3 ≤ n`, `bczOps n ≤ coronOps n`. | PCQ |
| `bczRand_le_coronRand` | `Gadgets/HighOrderB2A.lean` | For `2 ≤ n`, `bczRand n ≤ coronRand n`. | PCQ |
| `bczOps_isTheta` | `Gadgets/HighOrderB2A.lean` | `bczOps` is of the order `2 ^ n`. | PCQ |
| `bczRand_isTheta` | `Gadgets/HighOrderB2A.lean` | `bczRand` is of the order `2 ^ n`. | PCQ |
| `coronOps_isTheta` | `Gadgets/HighOrderB2A.lean` | `coronOps` is of the order `2 ^ n`. | PCQ |
| `not_isPolyBounded_bczOps` | `Gadgets/HighOrderB2A.lean` | `bczOps` has no polynomial bound. | PCQ |
| `BCZ.couple` | `Gadgets/BCZSimulation.lean` | Let `2 ≤ n`, `p + o ≤ n`, `L.card + T.card + a + b + m ≤ p`, `u ≤ o + m`, `v ≤ o + m`, and `u + v ≤ o + m + (n - 2)`. Let the child requests be in their budgets when `a + u ≤ n - 1` and `b + v ≤ n - 1`. Then one request of the parent is in its budget, and each pair of inputs that match it has a permutation of the refresh masks that satisfies the local probes and the two child requests. | PCQ |
| `BCZ.simulation_step` | `Gadgets/BCZSimulation.lean` | Let `2 ≤ n`, with the bounds of `BCZ.couple` for the parts of the probe set, the layout of the masks, the equations for the inputs of the children, and `hmatch` (equal local probes and child probes give equal parent probes). Then `SimulationAux` for the two children gives `SimulationAux` for the parent. | PCQ |
| `BCZ.run_cm` | `Gadgets/HighOrderB2A.lean` | Let the inputs `xs` be valid with `xs.length = n + 1`, and let `base + s.nextRand + bczRand n ≤ N`. Then `C n` adds `bczGates n` gates, consumes `bczRand n` random inputs, and returns `n` valid identifiers. For `1 ≤ n`, the sum of the outputs is the XOR of the inputs. | PCQ |
| `BCZ.simulate` | `Gadgets/HighOrderB2A.lean` | Let `1 ≤ n`, and let `C n` run from the state `s` to the state `t` with the hypotheses of `BCZ.run_cm`. If the internal probes are in the region that the call allocated, the output probes are returned identifiers, and the number of probes is at most `n`, then the probes have a simulation in the budget. | PCQ |
| `bczB2A_buildOk` | `Gadgets/HighOrderB2A.lean` | The program of the conversion is valid. | PCQ |
| `bczB2A_size` | `Gadgets/HighOrderB2A.lean` | The circuit has `bczGates n + 1` gates. | PCQ |
| `bczB2A_randCount` | `Gadgets/HighOrderB2A.lean` | The circuit uses `bczRand n` random words. | PCQ |
| `bczGates_le_bczOps` | `Gadgets/HighOrderB2A.lean` | `bczGates n ≤ bczOps n` for each `n`. | PCQ |
| `two_pow_le_bczGates` | `Gadgets/HighOrderB2A.lean` | For `1 ≤ n`, `2 ^ (n - 1) ≤ bczGates n`. | PCQ |
| `bczGates_isTheta` | `Gadgets/HighOrderB2A.lean` | `bczGates` is of the order `2 ^ n`. | PCQ |
| `bczB2A_size_kIndependent` | `Gadgets/HighOrderB2A.lean` | The number of gates does not depend on `k`. | PCQ |
| `bczB2A_randCount_kIndependent` | `Gadgets/HighOrderB2A.lean` | The number of random words does not depend on `k`. | PCQ |
| `bczB2A_implements` | `Gadgets/HighOrderB2A.lean` | For `1 ≤ n`, the circuit keeps the secret, from a Boolean sharing to an arithmetic sharing. | PCQ |
| `bczB2A_isSNI` | `Gadgets/HighOrderB2A.lean` | For `1 ≤ n`, the circuit is SNI for the order `n - 1`. | PCQ |

## 16. Lower bounds

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `MaskedCircuit.le_randCount_of_xorRefresh` | `LowerBounds/Refresh/Randomness.lean` | A correct XOR refresh with SNI of order n − 1 needs at least n − 1 random words for k ≥ 1. | PCQ |
| `sniComplexity_xorRefresh_two` | `LowerBounds/Refresh/Randomness.lean` | At positive width a two-share SNI refresh of order one needs exactly one random word. | PCQ |
| `sniComplexity_xorRefresh_three` | `LowerBounds/Refresh/ThreeShares.lean` | At positive width a three-share SNI refresh of order two needs exactly two random words. | PCQ |
| `sniComplexity_xorRefresh_three_one` | `LowerBounds/Refresh/LowOrder.lean` | At positive width a three-share SNI refresh of order one needs exactly one random word. | PCQ |
| `oneRandRefresh_isSNI` | `LowerBounds/Refresh/LowOrder.lean` | The three-share circuit with one random word has SNI at order one. | PCQ |
| `oneRandRefresh_not_isUniform` | `LowerBounds/Refresh/LowOrder.lean` | For k ≥ 1 the first output share of that circuit fails uniformity at every fixed input. | PCQ |
| `minCost_outputsSimulatable_xorRefresh` | `LowerBounds/Refresh/Randomness.lean` | At positive width the minimum for a well-formed correct XOR refresh with output-only simulation through n − 1 is n − 1 random words. | PCQ |
| `le_andCount_of_a2b_shares` | `LowerBounds/AndCount/Conversion.lean` | With more than 2^e input shares a correct bit A2B uses at least 2^e times the truncated difference k − 1 − e in AND gates. | PCQ |
| `le_andCount_of_a2b` | `LowerBounds/AndCount/Conversion.lean` | With at least two input shares a correct bit A2B uses at least k − 1 AND gates. | PCQ |
| `minCost_andCount_a2b` | `LowerBounds/AndCount/Conversion.lean` | For two input shares and positive output share count the minimum for correctness and well-formedness is k − 1 AND gates. | PCQ |
| `minCost_andCount_maskedAdd` | `LowerBounds/AndCount/Conversion.lean` | For positive input and output share counts the same minimum holds for adding two XOR-shared words. | PCQ |
| `one_le_andCount_of_b2a` | `LowerBounds/AndCount/TrivialB2A.lean` | For k ≥ 2, positive input share count and at most five output shares, correct one-probe secure bit B2A needs at least one AND. | PCQ |
| `affineB2A_implements` | `LowerBounds/AndCount/TrivialB2A.lean` | The width-two Boolean converter maps two XOR shares to six additive shares after packing. | PCQ |
| `affineB2A_andCount` | `LowerBounds/AndCount/TrivialB2A.lean` | It uses zero bit AND gates. | PCQ |
| `affineB2A_isProbingSecure` | `LowerBounds/AndCount/TrivialB2A.lean` | It protects against one bit probe. | PCQ |
| `MultRandomness.isUniform_outputs_of_isLooseNI` | `LowerBounds/MultRandomness/Linear.lean` | For correct additive multiplication with d + 1 shares over a finite commutative ring and loose NI of order d, deleting any output coordinate gives a uniform tuple for every input. | PCQ |
| `MultRandomness.le_randomness_of_isNI` | `LowerBounds/MultRandomness/Linear.lean` | Over a nontrivial finite commutative ring, correct multiplication with d + 1 shares and NI of order d needs at least d random ring elements. | PCQ |
| `MultRandomness.niComplexity_bool_two` | `LowerBounds/MultRandomness/Comparison.lean` | The minimum for three-share Boolean AND with NI of order two is two random bits. | PCQ |
| `MultRandomness.le_randomness_of_isLooseNI` | `LowerBounds/MultRandomness/Linear.lean` | For the surjective operation with absorbing zero of Section 9.5, loose NI at order d and the output sum equation require d fresh group elements when nI > d and the selected port has d + 1 shares. | PCQ |
| `MultRandomness.proposition_5_6` | `LowerBounds/MultRandomness/Proposition.lean` | Over a finite field, a correct d + 1 share multiplication with loose NI of order d, visible random inputs and biaffine outputs requires at least ⌊(d + 1)/2⌋ field elements. | PCQ |
| `MultRandomness.niComplexity_mod_one` | `LowerBounds/MultRandomness/FirstOrder.lean` | For q > 1 the NI minimum for two-share multiplication modulo q at order one is one random residue. | PCQ |
| `MultRandomness.niComplexity_word_one` | `LowerBounds/MultRandomness/Comparison.lean` | For k > 0 the corresponding two-share bitwise AND minimum is one random word. | PCQ |
| `MultRandomness.niComplexity_bool_one` | `LowerBounds/MultRandomness/Comparison.lean` | For two-share Boolean AND at order one the NI minimum is one random bit. | PCQ |

## 17. Simulation and security orders

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `Simulatable.inter` | `Security/Folklore/Intersection.lean` | Two simulation families on the full input product give a simulation on their pointwise intersection. | PCQ |
| `simulatable_iff_simSupport_subset` | `Security/Folklore/Intersection.lean` | With finitely many input ports, a family simulates exactly when it contains the distributional support in every row. | PCQ |
| `exists_not_exists_isLeast_simulatable` | `Security/Folklore/Intersection.lean` | Some Boolean observations with countably many one-share inputs have no least simulation family. | PCQ |
| `not_simulatableOn_inter` | `Security/Folklore/Intersection.lean` | At positive width and a fixed XOR secret with at least two shares, share zero and its complement each suffice to simulate the first share. Their intersection fails. | PCQ |
| `SimulatableOn.inter_of_free` | `Security/Folklore/Intersection.lean` | For a solvable encoding on a fixed secret fibre, intersection works when each input has a position outside both families. | PCQ |
| `isLooseNI_iff_multRandomness` | `Security/LooseNIBridge.lean` | The two definitions of loose NI agree for every gadget and order. | PCQ |
| `isLooseNI_iff_isNI` | `Security/Folklore/LooseNI.lean` | With finitely many input ports and visible input shares, loose and tight NI agree below the input share count. | PCQ |
| `MaskedCircuit.isLooseNI_iff_isNI` | `Security/Folklore/LooseNI.lean` | Complete masked circuits with finite input ports satisfy the same equivalence below the input share count. | PCQ |
| `exists_isLooseNI_not_isNI` | `Security/Folklore/LooseNI.lean` | For k ≥ 1 and 2 ≤ t < n, a partial XOR satisfies loose NI and fails NI at t. | PCQ |
| `isLooseNI_not_isNI_of_le` | `Security/Folklore/LooseNI.lean` | For k ≥ 1 and 2 ≤ n ≤ t, the full XOR with visible inputs satisfies loose NI and fails NI. | PCQ |
| `exists_inputsProbeable_isLooseNI_not_isNI` | `Security/Folklore/LooseNI.lean` | For 2 ≤ t < n, some gadget with countably many ports and visible inputs satisfies loose NI and fails NI. | PCQ |
| `IsNI.of_pred` | `Security/Folklore/Order.lean` | NI at one less than the input share count gives NI at every order. | PCQ |
| `IsPINI.of_pred` | `Security/Folklore/Order.lean` | PINI at order n − 1 gives PINI at every order for finite output ports. | PCQ |
| `IsSNI.lt_of_implements` | `Security/Folklore/Order.lean` | With nonempty randomness, surjective input encoding and a specified output that takes two secret values, correctness and SNI imply order below the output share count. | PCQ |
| `IsProbingSecure.lt_of_inputsProbeable` | `Security/Folklore/Order.lean` | With visible shares, finite nonempty input ports, nonempty tapes, nontrivial finite values and surjective decoding, probing security requires t below the input share count. | PCQ |
| `crossXor_isProbingSecure_iff` | `Security/Folklore/Separations.lean` | At positive width, cross XOR on n + 2 shares is probing secure exactly for t ≤ n + 1. | PCQ |
| `crossXor_not_isNI` | `Security/Folklore/Separations.lean` | At positive width, cross XOR fails NI at each positive order. | PCQ |
| `iswMul_fanOut_isProbingSecure_iff` | `Security/Folklore/FanOutInstances.lean` | For positive n and k, ISW with both inputs fed the same sharing is probing secure exactly for 2t < n. | PCQ |
| `permXor_fanOut_isProbingSecure_iff` | `Security/Folklore/FanOutInstances.lean` | For positive n and k, reversed XOR with a repeated input has the same threshold. | PCQ |
| `domAnd_fanOut` | `Security/Folklore/FanOutInstances.lean` | The two-share AND is SNI at order one. Repeating the input breaks one-probe security. | PCQ |

## 18. Networks and position labels

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `Network.implements` | `Composition/Correctness.lean` | Cells implementing the given functions in a common encoding implement network evaluation. | PCQ |
| `Network.isPINI` | `Composition/PINI.lean` | With finite available sharings, PINI cells give a PINI network at the same order. | PCQ |
| `Network.isPINI_select` | `Composition/PINI.lean` | Any finite selection from those sharings also preserves PINI. | PCQ |
| `Network.isNI_of_singlePath` | `Composition/NI.lean` | NI cells, SNI for marked cells and the single-path condition give NI. | PCQ |
| `Network.isSNI_of_singlePath` | `Composition/NI.lean` | Under those hypotheses, selecting outputs of SNI producers gives SNI. | PCQ |
| `Network.isNI` | `Composition/NI.lean` | Single use outside refreshes and at most one output per NI cell suffice for NI. | PCQ |
| `Network.isSNI` | `Composition/NI.lean` | Under those hypotheses, selecting outputs of SNI producers gives SNI. | PCQ |
| `swapXor_cells_isNI` | `Composition/Counterexamples.lean` | Every cell of the swap and XOR network is NI at every order. | PCQ |
| `swapXor_singleUse` | `Composition/Counterexamples.lean` | The network satisfies single use at every order. | PCQ |
| `swapXor_not_isNI` | `Composition/Counterexamples.lean` | The network fails order-one NI. | PCQ |
| `squareIsw_not_isNI` | `Composition/Counterexamples.lean` | Repeating the input of ISW fails order-one NI for n ≥ 2 and k ≥ 1. | PCQ |
| `IsSNI.isPINI` | `Composition/PINI.lean` | With at most one input and one output port and equal share counts, SNI implies PINI. | PCQ |
| `IsSNI.refresh_mul_isPINI` | `Composition/RefreshMul.lean` | Refreshing the first input of a two-input SNI gadget with at most one output port by an SNI stage gives PINI on the selected final outputs. | PCQ |
| `IsPINIOn.comp` | `Security/MixedPINI/Composition.lean` | Matching middle labels give composition for mixed PINI with finite middle and final port types. | PCQ |
| `IsPINIOn.isNI` | `Security/MixedPINI/Defs.lean` | Injective input labels turn mixed PINI into NI. | PCQ |
| `isSNI_iff_isPINIOn_disjoint` | `Security/MixedPINI/Defs.lean` | For exactly one input and at most one output port, SNI is mixed PINI with disjoint sum labels. | PCQ |
| `isPINIOn_iff_isPINI` | `Security/MixedPINI/Defs.lean` | With the same injective labels on both interfaces mixed PINI is ordinary PINI. | PCQ |
| `bczCore_full_order` | `Security/MixedPINI/BCZCore.lean` | At n ≥ 1 and exactly n total requests the BCZ core admits simulation from at most n shares or from the decoded secret alone. | PCQ |
| `bczCore_outputs_not_simulatable` | `Security/MixedPINI/BCZCore.lean` | For n, k ≥ 1, at most n input shares cannot simulate all n core outputs. | PCQ |
| `goubinSNI_isPINI` | `Security/MixedPINI/Conversions.lean` | The refreshed two-share Goubin B2A circuit satisfies PINI at every order. | PCQ |
| `bczB2A_isPINI` | `Security/MixedPINI/Conversions.lean` | For n ≥ 1 the BCZ circuit satisfies PINI at every order. | PCQ |
| `comp_goubinA2B_not_isPINI` | `Security/MixedPINI/Conversions.lean` | For k ≥ 2 appending a two-share unary gadget with a nonempty finite tape to Goubin A2B cannot give positive-order PINI. | PCQ |
| `comp_goubinB2A_not_isPINI` | `Security/MixedPINI/Conversions.lean` | For k ≥ 2 the same exclusion applies to Goubin B2A. | PCQ |
| `bczCore_isPINIOn_iff` | `Security/MixedPINI/BCZCore.lean` | For n, k ≥ 1, mixed PINI holds on the BCZ core exactly when t is below the number of distinct output labels or those labels cover the input labels. | PCQ |
| `goubinA2B_not_isNI` | `Security/MixedPINI/Conversions.lean` | For k ≥ 2 the Goubin A2B circuit fails NI at order one. | PCQ |
| `goubinB2A_isPINI_iff_order` | `Security/MixedPINI/OneRand.lean` | Goubin B2A is PINI exactly for t = 0 or k ≤ 1. | PCQ |
| `goubinA2B_isPINI_iff_order` | `Security/MixedPINI/OneRand.lean` | Goubin A2B is PINI exactly for t = 0 or k ≤ 1. | PCQ |
| `goubinB2AOneRand_output` | `Security/MixedPINI/OneRand.lean` | The second share is the old second share XOR the coin. The first is the secret minus this share. | PCQ |
| `goubinA2BOneRand_output` | `Security/MixedPINI/OneRand.lean` | The second share is the old second share XOR the coin. The first is the secret XOR this share. | PCQ |
| `goubinB2AOneRand_isSNI` | `Security/MixedPINI/OneRand.lean` | The one-word B2A circuit is SNI at order one. | PCQ |
| `goubinA2BOneRand_isSNI` | `Security/MixedPINI/OneRand.lean` | The one-word A2B circuit is SNI at order one. | PCQ |
| `goubinB2AOneRand_isPINI` | `Security/MixedPINI/OneRand.lean` | The one-word B2A circuit is PINI at every order. | PCQ |
| `goubinA2BOneRand_isPINI` | `Security/MixedPINI/OneRand.lean` | The one-word A2B circuit is PINI at every order. | PCQ |
| `goubinB2AOneRand_size` | `Security/MixedPINI/OneRand.lean` | The one-word B2A has seven gates. | PCQ |
| `goubinA2BOneRand_size` | `Security/MixedPINI/OneRand.lean` | For k ≥ 1 the one-word A2B has 5k + 5 gates. | PCQ |
| `one_le_randCount_of_isPINI_b2a` | `Security/MixedPINI/Conversions.lean` | For k ≥ 2 a correct order-one PINI two-share B2A requires at least one fresh word. | PCQ |
| `one_le_randCount_of_isPINI_a2b` | `Security/MixedPINI/Conversions.lean` | For k ≥ 2 a correct order-one PINI two-share A2B requires at least one fresh word. | PCQ |

## 19. Word and table conversions

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `coronB2A_implements` | `Gadgets/Coron17/HighOrder.lean` | The Coron conversion preserves the secret from XOR to addition. | PCQ |
| `coronB2A_isSNI` | `Gadgets/Coron17/HighOrder.lean` | The Coron circuit is SNI at order n − 1. | PCQ |
| `coronB2A_randCount` | `Gadgets/Coron17/HighOrder.lean` | The number of random words is coronRand n. | PCQ |
| `coronB2A_size_add_coronRand` | `Gadgets/Coron17/HighOrder.lean` | Size plus random words plus coronSelect n equals coronOps n + 1. | PCQ |
| `secAdd_implements` | `Gadgets/CGV14/Conversion.lean` | The CGV adder adds two XOR-shared words. | PCQ |
| `secAddRipple_implements` | `Gadgets/CGV14/Ripple.lean` | The ripple adder adds two XOR-shared words. | PCQ |
| `secAdd_isNI` | `Gadgets/CGV14/Conversion.lean` | The CGV adder is NI at order n − 1. | PCQ |
| `secAddRipple_isNI` | `Gadgets/CGV14/Ripple.lean` | The ripple adder is NI at order n − 1. | PCQ |
| `secAdd_not_isSNI` | `Gadgets/CGV14/NotSNI.lean` | The CGV adder fails order-one SNI for positive n and k. | PCQ |
| `secAddRipple_not_isSNI` | `Gadgets/CGV14/NotSNI.lean` | The ripple adder fails order-one SNI for positive n and k. | PCQ |
| `cgvA2B_implements` | `Gadgets/CGV14/Conversion.lean` | CGV A2B converts additive shares to XOR shares. | PCQ |
| `cgvA2B_isSNI` | `Gadgets/CGV14/Conversion.lean` | CGV A2B is SNI at order n − 1. | PCQ |
| `cgvA2B_size` | `Gadgets/CGV14/Conversion.lean` | The conversion has cgvA2BGates n k + 1 gates. | PCQ |
| `cgvA2B_randCount` | `Gadgets/CGV14/Conversion.lean` | The conversion uses cgvA2BRand n k random words. | PCQ |
| `cgvA2BGates_eq` | `Gadgets/CGV14/Conversion.lean` | For k ≥ 1 the gate recurrence gives (n − 1)(2n + 3n²k). | PCQ |
| `cgvA2BRand_eq` | `Gadgets/CGV14/Conversion.lean` | For k ≥ 1 the random word recurrence gives (n − 1)(n + kn(n − 1)/2). | P |
| `coronB2A_isUniform_output` | `Gadgets/Coron17/HighOrder.lean` | For n > 0 the Coron program returns a uniform additive sharing on every fixed input. | PCQ |
| `cgvA2B_isUniform_output` | `Gadgets/CGV14/Conversion.lean` | For n > 0 the CGV conversion returns a uniform XOR sharing on every fixed input. | PCQ |
| `ksA2B_implements` | `Gadgets/KoggeStone/A2B.lean` | The two-share prefix circuit converts additive shares to XOR shares. | PCQ |
| `ksA2B_isProbingSecure` | `Gadgets/KoggeStone/A2B.lean` | The prefix circuit is secure against one probe. | PCQ |
| `ksA2B_not_isNI` | `Gadgets/KoggeStone/A2B.lean` | For k ≥ 2 the prefix circuit fails order-one NI. | PCQ |
| `ksA2B_size` | `Gadgets/KoggeStone/A2B.lean` | With r = ksRounds k the prefix circuit has 28r − 3 word gates. | PCQ |
| `ksA2B_andGateCount` | `Gadgets/KoggeStone/A2B.lean` | It has 8r − 2 word AND gates. | PCQ |
| `ksA2B_randCount` | `Gadgets/KoggeStone/Circuit.lean` | It consumes three random words. | PCQ |
| `ksA2B_size_lt_goubinA2B_size` | `Gadgets/KoggeStone/A2B.lean` | For k ≥ 27 the prefix program has fewer gates than Goubin A2B. | PCQ |
| `ctA2B_implements` | `Gadgets/TableA2B/CoronTchulkine.lean` | The CT table circuit converts two additive shares at width cn to XOR shares. | PCQ |
| `ctA2B_isProbingSecure` | `Gadgets/TableA2B/CoronTchulkine.lean` | The CT circuit is secure against one probe for every chunk width c and count n. | PCQ |
| `ctA2B_not_isNI` | `Gadgets/TableA2B/CoronTchulkine.lean` | It fails order-one NI for cn ≥ 2. | PCQ |
| `ctA2B_size` | `Gadgets/TableA2B/CoronTchulkine.lean` | For n ≥ 1 it has 3·2^c + 19n + 5 gates. | PCQ |
| `ctA2B_lookupCount` | `Gadgets/TableA2B/CoronTchulkine.lean` | It uses n lookup gates. | PCQ |
| `debraizeA2B_implements` | `Gadgets/TableA2B/DebraizeCorrect.lean` | For c ≥ 1 and n ≥ 2 the Debraize circuit converts additive shares at width cn to XOR shares. | PCQ |
| `debraizeA2B_not_isProbingSecure` | `Gadgets/TableA2B/Debraize.lean` | For c ≥ 1 and n ≥ 2 it fails one-probe security. | PCQ |
| `debraizeA2B_size` | `Gadgets/TableA2B/DebraizeCorrect.lean` | For c ≥ 1 and n ≥ 2 it has 6·2^(c + 1) + 17n + 9 gates. | PCQ |
| `debraizeA2B_lookupCount` | `Gadgets/TableA2B/DebraizeCorrect.lean` | For c ≥ 1 and n ≥ 2 it uses n lookup gates. | PCQ |

## 20. Arithmetic modulo q

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `modRefresh_isSNI` | `Gadgets/ModQ/Linear.lean` | For q > 0 the additive refresh is SNI at order n − 1. | PCQ |
| `modMul_isSNI` | `Gadgets/ModQ/Mult.lean` | For q > 0 multiplication is SNI at order n − 1. | PCQ |
| `modAdd_isPINI` | `Gadgets/ModQ/Linear.lean` | For q > 0 sharewise addition is PINI at every order. | PCQ |
| `modAdd_not_isSNI` | `Gadgets/ModQ/Linear.lean` | For n ≥ 1 and q ≥ 2 addition fails SNI at every positive order. | PCQ |
| `b2aBit_isNI` | `Gadgets/ModQ/B2ABit.lean` | For q > 0 the bit converter is NI at every order. | PCQ |
| `secB2ABit_isSNI` | `Gadgets/ModQ/B2ABit.lean` | For q > 0 the refreshed bit converter is SNI at order n − 1. | PCQ |
| `secB2A_implements` | `Gadgets/ModQ/B2A.lean` | For k ≥ 1 the bit-port circuit computes the weighted sum of the k decoded inputs with weights 2^i. | PCQ |
| `secB2A_isTotalSNI` | `Gadgets/ModQ/B2A.lean` | For k, q ≥ 1 the circuit is SNI of order n − 1 with one total input budget across ports. | PCQ |
| `secB2A_isSNI` | `Gadgets/ModQ/B2A.lean` | For k, q ≥ 1 it is SNI at order n − 1. | PCQ |
| `secB2A_size` | `Gadgets/ModQ/B2A.lean` | For k ≥ 1 the circuit has k copies of the bit converter and 2n extra gates for each of the k − 1 later columns. | PCQ |
| `secB2A_randCount` | `Gadgets/ModQ/B2A.lean` | It uses kn(n − 1) random residues. | PCQ |
| `secB2AWord_correct` | `Gadgets/ModQ/B2A.lean` | For k ≥ 1 the output residues on word inputs sum to the residue of the decoded XOR word. | PCQ |
| `secB2AWord_isSNI` | `Gadgets/ModQ/B2A.lean` | For k, q ≥ 1 the word gadget is SNI at order n − 1. | PCQ |
| `secB2A_probing_bits` | `Gadgets/ModQ/B2A.lean` | For k, q ≥ 1 and n + 1 shares, at most n probes have identical laws on any two bit secrets under uniform independent Boolean sharings. | PCQ |
| `secB2AWord_probing` | `Gadgets/ModQ/B2A.lean` | For k, q ≥ 1 and n + 1 shares, the same holds for uniform XOR word sharings, including probes on extraction wires. | PCQ |

## 21. Extended observations

The composition rows use an extension that determines the upstream wires and a valid input map for the downstream gadget. The circuit rows use glitch cones.

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `RegisterCircuit.isExtension_glitchExt` | `Robust/Circuit.lean` | The wires at the boundary of a glitch cone determine the probed wire. | PCQ |
| `IsRobustPINI.transitionExt` | `Robust/Transition.lean` | When the extension determines its wires, robust PINI for combined probes gives robust PINI for the transitions alone. | PCQ |
| `IsRobustPINI.comp` | `Robust/Composition.lean` | With finite middle and output ports, robust PINI composes at the same order. | PCQ |
| `IsRobustNI.comp` | `Robust/Composition.lean` | With one middle sharing, robust NI composes at the same order. | PCQ |
| `IsRobustSNI.comp_isRobustNI` | `Robust/Composition.lean` | With one middle sharing, a robust NI stage followed by a robust SNI stage gives robust SNI. | PCQ |
| `hpc2Shares_implements` | `Robust/HPC2.lean` | The registered HPC2 family implements Boolean AND. | PCQ |
| `hpc2Shares_isRobustPINI` | `Robust/HPC2.lean` | The family has robust PINI for every n and order. | PCQ |
| `hpc2Shares_isRobustProbingSecure` | `Robust/HPC2.lean` | The n + 1 share instance is secure against n glitch probes. | PCQ |
| `hpc2Shares_size` | `Robust/HPC2.lean` | It has n(4 + 9(n − 1)) gates for n shares. | PCQ |
| `hpc2Shares_regCount` | `Robust/HPC2.lean` | It has n(2 + 4(n − 1)) registers for n shares. | PCQ |
| `hpc2Shares_two` | `Robust/HPC2.lean` | The family at two shares equals the named two-share HPC2 circuit. | PCQ |
| `hpc2_isRobustPINI` | `Robust/Mult.lean` | The separate two-share HPC2 circuit has robust PINI at every order. | PCQ |
| `hpc2_not_isRobustSNI` | `Robust/Mult.lean` | That circuit fails robust SNI at order one. | PCQ |
| `domAnd_not_isRobustProbingSecure` | `Robust/Mult.lean` | A single glitch probe breaks security of the combinational DOM circuit. | PCQ |
| `domAndReg_isRobustNI` | `Robust/Mult.lean` | The internally registered DOM circuit satisfies robust NI at every order. | PCQ |
| `domAndReg_not_isRobustSNI` | `Robust/Mult.lean` | It fails robust SNI at order one. | PCQ |
| `domAndReg_not_isRobustPINI` | `Robust/Mult.lean` | It fails robust PINI at order one. | PCQ |
| `domAndRegOut_isRobustSNI` | `Robust/Mult.lean` | With output registers it satisfies robust SNI at order one. | PCQ |
| `domAndRegOut_not_isRobustPINI` | `Robust/Mult.lean` | With output registers it still fails robust PINI at order one. | PCQ |
| `hpc2And3Flat_isRobustPINI` | `Robust/And3Flat.lean` | The flat three-input AND circuit satisfies robust PINI at every order. | PCQ |

## 22. Random probing

The probability bounds use 0 ≤ p ≤ 1. Failure counts refer to subsets of the specified eligible wires.

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `isProbingSecure_iff_failureCoeff` | `RandomProbing/Security.lean` | For finite wires, order-t probing security holds exactly when every failure count through t on the full set vanishes. | PCQ |
| `IsRandomProbingSecure.leakageDist_le` | `RandomProbing/Security.lean` | With a surjective encoding and nonempty tapes, a failure bound controls the leakage distance for every pair of secrets. | PCQ |
| `MaskedCircuit.hasAmplificationOrder` | `RandomProbing/Security.lean` | With nonempty input ports, nontrivial values and surjective encoding, a complete n + 1 share circuit secure at order n has first failure size n + 1 on its wires. | PCQ |
| `IsRPC.comp` | `RandomProbing/Composability.lean` | Serial composition with finite ports and disjoint wire sets adds the two RPC error bounds. | PCQ |
| `GadgetCircuit.isRandomProbingSecure` | `RandomProbing/Composability.lean` | With a t-private encoding and common RPC parameters, the circuit failure bound is its size times the per-gadget error. | PCQ |
| `goubinB2A_failureCoeff` | `RandomProbing/GoubinExact.lean` | For k ≥ 3 the full Goubin B2A failure table has first nonzero entry 15 at size two. Section 9.10 gives every entry. | PCQ |
| `goubinSNI_failureCoeff` | `RandomProbing/GoubinSNIExact.lean` | For k ≥ 3 the SNI variant has first nonzero entry 16 at size two. Section 9.10 gives every entry. | PCQ |
| `goubinB2A_failureFn_lt_goubinSNI` | `RandomProbing/GoubinSNIExact.lean` | For k ≥ 1 and 0 < p < 1, the Goubin B2A failure probability is strictly smaller than that of the SNI variant. | PCQ |
| `goubinB2A_failureFn_lt_goubinSNI_of_not_out` | `RandomProbing/GoubinSNIExact.lean` | For k ≥ 1 and 0 < p < 1 the same strict comparison holds after excluding all outputs. | PCQ |
| `goubinB2A_isRPC_one_le` | `RandomProbing/Gadgets.lean` | For k ≥ 2 every order-one RPC error bound for Goubin B2A is at least one. | PCQ |
| `goubinSNI_isRPC` | `RandomProbing/GoubinSNIExact.lean` | For every k and any set of m eligible wires, the SNI variant has an order-one RPC bound of 1 − (1 − p)^m. | PCQ |

## 23. Two-share conversion without fresh randomness

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `RandomFreeB2A.bitB2A_isRandomFree` | `Explore/RandomFreeB2A/Bit.lean` | The bit circuit builds correctly, converts XOR to additive shares and has one-probe security with no random bits. | PCQ |
| `RandomFreeB2A.bitB2A_size` | `Explore/RandomFreeB2A/Bit.lean` | Its size is 6(k − 1) − 1 with truncated subtraction. | PCQ |
| `RandomFreeB2A.bitB2A_andCount` | `Explore/RandomFreeB2A/Bit.lean` | It uses 2(k − 1) bit AND gates. | PCQ |
| `RandomFreeB2A.wordB2A_isRandomFree` | `Explore/RandomFreeB2A/Word.lean` | The word circuit gives a correct one-probe secure conversion without random words. | PCQ |
| `RandomFreeB2A.wordB2A_size` | `Explore/RandomFreeB2A/Word.lean` | It uses 20 word gates. | PCQ |
| `RandomFreeB2A.wordB2ATwo_isRandomFree` | `Explore/RandomFreeB2A/WordTwo.lean` | The specialized width-two word circuit has the same guarantees. | PCQ |
| `RandomFreeB2A.wordB2ATwo_size` | `Explore/RandomFreeB2A/WordTwo.lean` | That circuit has six word gates. | PCQ |
| `RandomFreeB2A.not_isNI_of_subsingleton` | `Explore/RandomFreeB2A/NonInterference.lean` | For k ≥ 2, nonempty ports, at least two input shares and a singleton tape type, a correct B2A identity conversion fails NI at every positive order. | PCQ |
| `RandomFreeB2A.not_isNI_bits_of_subsingleton` | `Explore/RandomFreeB2A/NonInterference.lean` | For k ≥ 2 a correct two-share B2A on bit ports with a singleton tape type fails NI at every positive order. | PCQ |
| `RandomFreeB2A.wordB2A_refresh_isSNI` | `Explore/RandomFreeB2A/Composition.lean` | With a two-share refresh before the deterministic word circuit, the composed gadget is SNI at order one. | PCQ |
| `RandomFreeB2AAlt.independent_iff_walsh` | `Explore/RandomFreeB2AAlt/Walsh.lean` | A bit is independent of the XOR secret exactly when the nonzero diagonal Walsh coefficients vanish. | PCQ |
| `RandomFreeB2AAlt.reachable_iff_independent` | `Explore/RandomFreeB2AAlt/Completeness.lean` | For k > 0 a bit is reachable by the permitted secure operations exactly when independent. | PCQ |
| `RandomFreeB2AAlt.conversion_iff_valid` | `Explore/RandomFreeB2AAlt/Completeness.lean` | For a valid output pair, reachability of each bit follows from the sum and independence requirements. | PCQ |
| `RandomFreeB2AAlt.ValidPair.exists_wordCircuit` | `Explore/RandomFreeB2AAlt/Word.lean` | Every valid pair has a correctly built word program with those outputs, one-probe security and no random words. | PCQ |
| `RandomFreeB2AAlt.wordCircuit_size` | `Explore/RandomFreeB2AAlt/Word.lean` | The explicit circuit costs one gate for k = 0 and 2 + 15(k − 1) otherwise. | PCQ |
| `RandomFreeB2AAlt.wordCircuit_isProbingSecure` | `Explore/RandomFreeB2AAlt/Word.lean` | This circuit is one-probe secure. | PCQ |

## 24. A2B costs and one-word B2A

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `a2bGateComplexity_le_iff` | `Explore/A2BCost/Model.lean` | The minimum is at most a natural C exactly when a secure two-share A2B circuit at width k uses at most C gates. | PCQ |
| `a2bGateComplexity_le_goubin` | `Explore/A2BCost/Model.lean` | For k ≥ 1 Goubin's circuit gives an upper bound of 5k + 5 gates. | PCQ |
| `a2bGateComplexity_eq_zero` | `Explore/A2BCost/Model.lean` | For k ≤ 1 the minimum is zero. | PCQ |
| `UniformA2B.size_circuit_eq` | `Explore/A2BCost/Model.lean` | A uniform text that passes the builder at width k contributes exactly one gate per instruction there. | PCQ |
| `A2BConstantCostQuestion.of_uniform` | `Explore/A2BCost/Model.lean` | One valid secure text for all widths implies a common gate bound. | PCQ |
| `a2bConstantCostQuestion_iff` | `Explore/A2BCost/Model.lean` | Bounded cost is equivalent to a single natural bound with a secure witness at each width. | PCQ |
| `xorNonlinearCount_pos_of_implements` | `Explore/A2BCost/Necessary.lean` | At k ≥ 2 correctness requires negation, AND, OR, addition or subtraction. | PCQ |
| `addNonaffineCount_pos` | `Explore/A2BCost/Necessary.lean` | At k ≥ 2 correctness and one-probe security require a right shift, XOR, AND or OR. | PCQ |
| `A2BCost.trace_hasXorDegreeLE` | `Explore/A2BCost/Degree.lean` | With XOR-affine inputs in one word and no arithmetic gates, each wire has degree at most 2^b for b AND and OR gates. | PCQ |
| `not_hasXorDegreeLE_addSplit` | `Explore/A2BCost/Degree.lean` | At k ≥ 1 the sum of the low bit of y and y shifted right by one has degree at least k. | PCQ |
| `le_two_pow_andOrCount` | `Explore/A2BCost/Degree.lean` | For correct A2B without arithmetic gates, k ≤ 2^b where b counts AND and OR. | PCQ |
| `arithCount_pos_of_lt` | `Explore/A2BCost/Bounds.lean` | If 2^g < k, a correct g-gate circuit needs negation, addition or subtraction. | PCQ |
| `IsSecureA2B.necessary` | `Explore/A2BCost/Bounds.lean` | From width two, each affine test must reject at least one gate. If 2^g < k for g gates, the circuit needs an arithmetic gate. | PCQ |
| `three_le_size_of_isSecureA2B` | `Explore/A2BCost/Three.lean` | Every secure two-share A2B circuit at k ≥ 2 uses at least three gates. | PCQ |
| `three_le_a2bGateComplexity` | `Explore/A2BCost/Three.lean` | The unrestricted minimum is at least three at k ≥ 2. | PCQ |
| `A2BCost.output_sources` | `Explore/A2BCost/Three.lean` | For secure A2B at k ≥ 2 the two output wires together use both shares and at most g + 1 distinct sources in a g-gate circuit. | PCQ |
| `IsSecureA2B.reduce_randomness` | `Explore/A2BCost/Randomness.lean` | At k ≥ 2 a secure g-gate circuit admits a secure circuit of the same size using at most g − 1 fresh words. | PCQ |
| `a2bTwoBit_size` | `Explore/A2BCost/Small.lean` | The width-two circuit with one fresh word uses four gates. | PCQ |
| `isSecureA2B_a2bTwoBit` | `Explore/A2BCost/Small.lean` | The four-gate circuit is a secure A2B at width two. | PCQ |
| `a2bGateComplexity_two_le` | `Explore/A2BCost/Small.lean` | The width-two minimum is at most four. | PCQ |
| `a2bTwoBitNoRand_size` | `Explore/A2BCost/Small.lean` | The width-two circuit without fresh words uses six gates. | PCQ |
| `isSecureA2B_a2bTwoBitNoRand` | `Explore/A2BCost/Small.lean` | The six-gate deterministic circuit is a secure A2B at width two. | PCQ |
| `isXorAffine_add_xor_iff` | `Explore/A2BCost/Small.lean` | The map r ↦ (A + r) ⊕ r is XOR-affine for all A if and only if k ≤ 2. | PCQ |
| `a2bTwoBit_not_implements` | `Explore/A2BCost/Small.lean` | The four-gate text fails correctness at every k ≥ 3. | PCQ |
| `shortA2B_size` | `Explore/A2BCost/Short.lean` | For k ≥ 3 the shortened carry loop uses 5k + 3 gates. | PCQ |
| `shortA2B_output` | `Explore/A2BCost/Short.lean` | For k ≥ 3 both shares agree with Goubin's outputs at every input and tape. | PCQ |
| `isSecureA2B_shortA2B` | `Explore/A2BCost/Short.lean` | The shortened circuit is a secure A2B for k ≥ 3. | PCQ |
| `a2bGateComplexity_le_short` | `Explore/A2BCost/Short.lean` | The minimum is at most 5k + 3 gates for k ≥ 3. | PCQ |
| `A2BCostAlt.Serial.secure` | `Explore/A2BCostAlt/SerialProof.lean` | The serial word circuit gives a well-formed, correct, one-probe secure A2B implementation. | PCQ |
| `A2BCostAlt.Serial.size` | `Explore/A2BCostAlt/SerialProof.lean` | Its size is 3 + 14(k − 1). | PCQ |
| `A2BCostAlt.Serial.randomness_minimum` | `Explore/A2BCostAlt/SerialProof.lean` | The minimum number of fresh words for one-probe secure two-share A2B is zero. | PCQ |
| `A2BCostAlt.fast_spec` | `Explore/A2BCostAlt/SerialProof.lean` | The parallel A2B uses at most one fresh word, is correct and one-probe secure, beats Goubin in gate count for k ≥ 1 and uses at most 18 + 16⌈log₂(k − 2)⌉ gates. | PCQ |
| `A2BCostAlt.reuse_spec` | `Explore/A2BCostAlt/SerialProof.lean` | The reuse circuit has the same security and correctness, no arithmetic gates, at most the parallel size and exactly one random word for k ≥ 2, zero otherwise. | PCQ |
| `A2BCostAlt.restrictedCost_bounds` | `Explore/A2BCostAlt/SerialProof.lean` | With arithmetic gates excluded the minimum is between ⌈log₂ k⌉ and 18 + 16⌈log₂(k − 2)⌉ using natural ceiling logs. | PCQ |
| `A2BCostAlt.reuse_32` | `Explore/A2BCostAlt/SerialProof.lean` | At width 32 the reuse exponent is three, the round count is four and the size is 78. | PCQ |
| `oneWordB2A_output` | `Explore/New/OneWord.lean` | The two outputs are the XOR secret minus the random word and the random word itself. | PCQ |
| `oneWordB2A_isSNI` | `Explore/New/OneWord.lean` | One random word gives order-one SNI. | PCQ |
| `oneWordB2A_depth` | `Explore/New/OneWord.lean` | With unit gate costs the depth is four. | PCQ |
| `oneWordB2A_uniform_fixed` | `Explore/New/Conversions.lean` | For each fixed input the output law is uniform on additive sharings. | PCQ |
| `exists_b2a_isSNI_iff` | `Explore/New/Randomness.lean` | For a finite nonempty tape space a correct order-one SNI B2A gadget exists exactly when 2^k divides the tape count. | PCQ |
| `b2a_sni_randCount_eq_one` | `Explore/New/Randomness.lean` | For k > 0 the minimum for order-one SNI B2A is one random word. | PCQ |
| `IsSNI.uniform_output` | `Explore/New/OutputLaw.lean` | For a correct SNI gadget of order n − 1 with nonempty tapes and a designated output surjective on decoded inputs, each fixed input gives the uniform law on output sharings. | PCQ |
| `IsProbingSecure.uniform_output` | `Explore/New/OutputLaw.lean` | For correct order n − 1 probing security with nonempty tapes, surjective input encoding and surjective designated secret output, the same law holds over random sharings of each input secret. | PCQ |
| `shortMaskB2A_implements` | `Explore/New/ShortMask.lean` | The d + 2 bit gadget with a d + 1 bit tape converts XOR to additive shares. | PCQ |
| `shortMaskB2A_isProbingSecure` | `Explore/New/ShortMask.lean` | This gadget has one-probe security. | PCQ |
| `IsProbingSecure.compShared` | `Explore/New/Reuse.lean` | Two one-probe secure stages can share a tape with one middle sharing, surjective encodings, a uniform first output on sharings and pointwise independence of that output from the tape. | PCQ |
| `GoubinRounds.circuit_implements` | `Explore/New/Rounds.lean` | The circuit implements the specified list of rounds on a two-share XOR encoding. | PCQ |
| `GoubinRounds.circuit_isProbingSecure` | `Explore/New/Rounds.lean` | It is one-probe secure. | PCQ |
| `GoubinRounds.circuit_randCount` | `Explore/New/Rounds.lean` | An empty list uses zero fresh words. Every nonempty list uses one. | PCQ |
| `GoubinRounds.circuit_size` | `Explore/New/Rounds.lean` | Each round contributes 21 + 5(k − 1) gates. | PCQ |

## 25. Refresh with four and five shares

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `exists_refresh_four_three_random_iff` | `Explore/Refresh4/Main.lean` | For k > 0 a four-share strong refresh with exactly three fresh words exists exactly for k ≥ 2. | PCQ |
| `exists_precomputed_refresh_iff` | `Explore/Refresh4/Main.lean` | For k > 0 a four-share strong refresh using three fresh words and precomputing its masks exists exactly for k ≥ 3. | PCQ |
| `fourRefresh_isSNI` | `Explore/Refresh4/Four.lean` | For k ≥ 2 the four-share construction is SNI at order three. | PCQ |
| `wideRefresh_isSNI` | `Explore/Refresh4/Wide.lean` | For k ≥ 3 the wide construction is SNI at order three. | PCQ |
| `isLeast_randCount_four_one` | `Explore/Refresh4/Main.lean` | At width one the minimum for four shares is four fresh words. | PCQ |
| `not_isSNI_of_arity_le` | `Explore/Refresh4/Impossible.lean` | For n ≥ 4 and Boolean gates of arity at most n − 2, any correct n-share refresh with at most n − 1 random bits fails SNI at order n − 1. | PCQ |
| `isLeast_randCount_four` | `Explore/Refresh4/Main.lean` | At positive width without right shifts the minimum for four shares is four fresh words. | PCQ |
| `isLeast_randCount_five` | `Explore/Refresh4/Main.lean` | At positive width without right shifts the minimum for five shares is five fresh words. | PCQ |
| `MaskedCircuit.isSNI_iff_neededShares` | `Explore/Refresh4/Affine.lean` | With finite input ports and zero XOR-nonlinear gate count, SNI is equivalent to bounding the required input shares per port by the internal probe count for every allowed request. | PCQ |

## 26. Verified decisions and simulation sets

The four fast decisions use a verified model, finite enumerated input ports and finite inhabited values with decidable equality.

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `fastIsProbingSecure_iff` | `Tools/FastCheck/Decide.lean` | The fast probing test returns true exactly for probing security with the supplied encoding. | PCQ |
| `fastIsNI_iff` | `Tools/FastCheck/Decide.lean` | The fast NI test returns true exactly for NI. | PCQ |
| `fastIsSNI_iff` | `Tools/FastCheck/Decide.lean` | With finite output ports the fast SNI test returns true exactly for SNI. | PCQ |
| `fastIsPINI_iff` | `Tools/FastCheck/Decide.lean` | With finite output ports and equal share counts the fast PINI test returns true exactly for PINI. | PCQ |
| `FastCheck.bitwise_simulatable_iff` | `Tools/FastCheck/Bitwise.lean` | For k > 0 and lines passing the bitwise operation test, word and column observations are simulatable on exactly the same share families. | PCQ |
| `FastCheck.batchedSNI_iff` | `Tools/FastCheck/Batched.lean` | For finite enumerated ports, a bijection to digits and positive batch sizes, the batched decision agrees with SNI. | PCQ |
| `FastCheck.leastShares_eq_simSupport` | `Security/LeastSetBridge.lean` | The intersection of all simulation families equals the shares that can affect the observation law, even for infinite input ports. | PCQ |
| `neededShares_eq_simSupport` | `Security/LeastSetBridge.lean` | For finite indices and XOR-affine observations the cancellation test gives the distributional support. | PCQ |
| `neededShares_eq_leastShares` | `Security/LeastSetBridge.lean` | For the same observations the cancellation test gives the intersection of all simulation families. | PCQ |

## 27. Joined bounds, output laws and program identities

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `Joined.b2a_randCount_minima` | `Explore/Joined.lean` | For two-share B2A at k ≥ 2 the NI and SNI minima at order one both equal one fresh word. | PCQ |
| `Joined.randCount_ge` | `Explore/Joined2.lean` | At positive width a correct XOR refresh with SNI of order n − 1 uses at least n − 1 fresh words. | PCQ |
| `Joined.isLeast_randCount_four_of_two_le` | `Explore/Joined2.lean` | For k ≥ 2 the four-share strong refresh minimum is three words. | PCQ |
| `Joined.sniComplexity_xorRefresh_four` | `Explore/Joined2.lean` | For k ≥ 2 the order-three SNI complexity of four-share XOR refresh is three random words. | PCQ |
| `Joined.sniComplexity_xorRefresh_four_one` | `Explore/Joined2.lean` | At width one this complexity is four random words. | PCQ |
| `Joined.isSecureA2B_ksA2B` | `Explore/Joined3.lean` | The prefix circuit is an admissible secure A2B witness at every width. | PCQ |
| `Joined.a2bGateComplexity_le_ks` | `Explore/Joined3.lean` | The unrestricted minimum is at most 28 times the prefix round count minus three. | PCQ |
| `Joined.a2bGateComplexity_le_min` | `Explore/Joined3.lean` | For k ≥ 3 take the smaller of the shortened loop and prefix bounds. | PCQ |
| `Joined.ksA2B_size_lt_shortBound_iff` | `Explore/Joined3.lean` | The prefix size is strictly below 5k + 3 exactly for k ≥ 27. | PCQ |
| `Joined.a2bGateComplexity_natCast_toNat` | `Explore/Joined3.lean` | The natural value of the gate minimum casts back to its exact extended value at every width. | PCQ |
| `Joined.a2bGateComplexity_isBigOAtTop` | `Explore/Joined3.lean` | The natural gate minimum is O(log k). | PCQ |
| `Joined.isSecureA2B_fast` | `Explore/Joined3.lean` | The selected parallel circuit meets the secure specification for every k. | PCQ |
| `Joined.a2bGateComplexity_le_fast` | `Explore/Joined3.lean` | The upper bound is zero for k ≤ 1 and the selected parallel gate count otherwise. | PCQ |
| `Joined.isSecureA2B_reuse` | `Explore/Joined3.lean` | The circuit with shared products meets the secure specification for every k. | PCQ |
| `Joined.a2bGateComplexity_le_reuse` | `Explore/Joined3.lean` | The upper bound is zero for k ≤ 1 and the selected shared-product count otherwise. | PCQ |
| `Joined.reuse_le_min` | `Explore/Joined3.lean` | For k ≥ 3 the shared-product count meets both the prefix and shortened loop bounds. | PCQ |
| `Joined.a2bGateComplexity_bounds` | `Explore/Joined3.lean` | For k ≥ 2 the minimum is at least three. The upper bound is four at width two and the shared-product count at larger widths. | PCQ |
| `Joined.two_mul_clog_le_size` | `Explore/Joined3.lean` | A correct two-share A2B without arithmetic uses at least twice the natural ceiling logarithm of k in base two. | PCQ |
| `Joined.restrictedCost_bounds` | `Explore/Joined3.lean` | The restricted minimum is at least the maximum of the full minimum and twice the ceiling logarithm. The shared-product circuit bounds it above. | PCQ |
| `Joined.le_andCount_of_matchesShares` | `Explore/Joined.lean` | Matching both output shares of a correct two-share word A2B requires at least k − 1 bit AND gates. | PCQ |
| `Joined.minCost_of_keepsSecond` | `Explore/Joined.lean` | When the circuit keeps the second input share this bound is exact. | PCQ |
| `Joined.ksA2B_bitCost` | `Explore/Joined.lean` | The minimum to match the prefix circuit is k − 1 bit AND gates. | PCQ |
| `Joined.fast_bitCost` | `Explore/Joined.lean` | The minimum to match the parallel circuit is k − 1 bit AND gates. | PCQ |
| `Joined.reuse_bitCost` | `Explore/Joined.lean` | The minimum to match the reuse circuit is k − 1 bit AND gates. | PCQ |
| `Joined.wordAnd_upper` | `Explore/Joined.lean` | For k ≥ 4 each of those three word programs uses at most 8(k − 1) word AND gates. | PCQ |
| `Joined.ksA2B_wordAnd_lt_bitBound` | `Explore/Joined.lean` | At width 64 the prefix circuit has 46 word AND gates and 46 < 63. | PCQ |
| `Joined.fixesShare_iff_cancellative` | `Explore/Joined.lean` | The fixed-share condition of mixed PINI equals cancellation for an encoding. | none |
| `Joined.cancellative_iff_shareBijective` | `Explore/Joined.lean` | Over finite values cancellation equals bijectivity in each share. | PCQ |
| `Joined.uniform_of_outputsSimulatable` | `Explore/Joined.lean` | With correctness and a designated output surjective on decoded inputs, simulation of up to n − 1 output probes without input shares gives equal counts on output sharings at each fixed input. | PCQ |
| `Joined.uniform_of_isSNI` | `Explore/Joined.lean` | SNI at order n − 1 gives those equal counts under the same correctness and surjectivity hypotheses. | PCQ |
| `Joined.hasUniformOutput_of_isSNI` | `Explore/Joined.lean` | The same hypotheses give the uniform output predicate. | PCQ |
| `Joined.uniform_restrict_of_isSNI` | `Explore/Joined.lean` | With cancellation, each proper projection is uniform under those SNI hypotheses. | PCQ |
| `Joined.uniform_except_of_isSNI` | `Explore/Joined.lean` | With correct SNI at order n − 1, a surjective input encoding and secret output and the fixed-share condition, deleting any one output share gives a uniform tuple. | PCQ |
| `Joined.b2a_uniform` | `Explore/Joined.lean` | Correct B2A with positive input and output counts and SNI at one below the output count gives the uniform sharing law for fixed inputs. | PCQ |
| `Joined.xorRefresh_uniform` | `Explore/Joined.lean` | A correct XOR refresh with SNI of order n − 1 has uniform output at each fixed input. | PCQ |
| `Joined.refresh_uniform_restrict` | `Explore/Joined.lean` | For nonempty finite values and sharewise bijective decoding, a correct SNI refresh of order n − 1 gives uniform proper projections. | PCQ |
| `Joined.randomFree_output_eq` | `Explore/Joined.lean` | The two explicit word B2A families without fresh words agree on both outputs. | PCQ |
| `Joined.wordCircuit_isRandomFree` | `Explore/Joined.lean` | The second program satisfies the first family's zero-randomness specification. | PCQ |
| `Joined.oneRand_program_ne` | `Explore/Joined.lean` | The two seven-gate B2A programs are distinct. | PCQ |
| `Joined.oneRand_output_eq` | `Explore/Joined.lean` | XORing the coin of the second program with the second input share makes the two output pairs equal. | PCQ |

## 28. Kernel proofs in the tests

These paths start at the repository root. The first two theorems belong to the separate test group. The remaining ones belong to the default group.

| Name | File | Statement | Axioms |
| --- | --- | --- | --- |
| `MaskingTest.RandomFreeB2AAlt.Minimum.binary_minimum` | `MaskingTest/Explore/RandomFreeB2AAlt/Minimum.lean` | At width two a valid pair fits a budget of n unrestricted binary gates exactly when n ≥ 4. | PCQ |
| `MaskingTest.RandomFreeB2AAlt.Minimum.basic_minimum` | `MaskingTest/Explore/RandomFreeB2AAlt/Minimum.lean` | At width two the bound for constants, NOT, XOR and AND is n ≥ 5. | PCQ |
| `MaskingTest.Review.X1.missing_input` | `MaskingTest/Review/X1/Circuits.lean` | A well-formed constant-zero implementation can be one-probe secure with an incomplete input layout. | PCQ |
| `MaskingTest.Review.X1.counter_only` | `MaskingTest/Review/X1/Circuits.lean` | The builder accepts an example whose random counter advances while the output copies the input. | PCQ |
| `MaskingTest.Review.X1.output_check` | `MaskingTest/Review/X1/Circuits.lean` | An invalid output identifier passes the local state flag and fails the final build check. | PCQ |
| `MaskingTest.Review.X1.zero_width_sni` | `MaskingTest/Review/X1/Circuits.lean` | Every gadget over zero-width words satisfies SNI at every order. | PCQ |
| `MaskingTest.Review.X1.empty_coins` | `MaskingTest/Review/X1/Semantics.lean` | For an empty tape type every implementation equation holds vacuously. | none |
| `MaskingTest.Review.X1.one_bit_sub` | `MaskingTest/Review/X1/Costs.lean` | One-bit subtraction is XOR. The tag excludes it and charges two operations in Goubin B2A. | PCQ |
| `MaskingTest.Review.X1.complement_tag` | `MaskingTest/Review/X1/Costs.lean` | Bitwise complement is all ones minus the argument. The additive tag excludes it. | PCQ |
| `MaskingTest.Review.X1.conversion_base` | `MaskingTest/Review/X1/Costs.lean` | At two shares the BCZ and Coron operation counts are 15 and 11, with two random words each. | PCQ |
| `MaskingTest.Review.X1.bcz_gap_step` | `MaskingTest/Review/X1/Costs.lean` | The one-step relation compares BCZ gate and random word costs with the operation recurrence. | PCQ |
| `MaskingTest.Review.X1.bcz_charged_lt` | `MaskingTest/Review/X1/Costs.lean` | For n ≥ 2 size plus random words is strictly below the BCZ operation count. | PCQ |
| `MaskingTest.Review.X2.refresh_words` | `MaskingTest/Review/X2/Uniform.lean` | An n + 1 share correct XOR refresh with SNI at order n needs n or more fresh words for positive width. | PCQ |
| `MaskingTest.Review.X2.intersection` | `MaskingTest/Review/X2/Simulation.lean` | Two simulation families give a simulation on their intersection. | PCQ |
| `MaskingTest.Review.X2.least_support` | `MaskingTest/Review/X2/Simulation.lean` | Every observation with finitely many input ports has a least simulation family. | PCQ |
| `MaskingTest.Review.X2.tight_of_loose` | `MaskingTest/Review/X2/Simulation.lean` | For finite input ports, visible input shares and t below the input share count, loose NI implies NI. | PCQ |
| `MaskingTest.Review.X2.Support.infinite_rows` | `MaskingTest/Review/X2/Support.lean` | There is a gadget with countably many three-share inputs and visible projections satisfying loose NI and failing NI at order two. | PCQ |
| `MaskingTest.Review.X2.all_orders` | `MaskingTest/Review/X2/Simulation.lean` | For finite output ports PINI at order n − 1 gives PINI at every order. | PCQ |
| `MaskingTest.Review.X2.failure_mono` | `MaskingTest/Review/X2/Observations.lean` | A set containing a failing probe set also fails. | PCQ |
| `MaskingTest.Review.X2.no_small_failure` | `MaskingTest/Review/X2/Observations.lean` | Probing security through order t excludes failing sets of size at most t. | PCQ |

## How to check this file

The check uses `lake env lean <file>`. These imports cover the names in all 28 sections. The commands show a library entry and a test entry.

```lean
import Masking
import MaskingTest
import MaskingTest.Explore.RandomFreeB2AAlt.Minimum
open Masking
#check @bczB2A_isSNI
#print axioms bczB2A_isSNI
#check @MaskingTest.RandomFreeB2AAlt.Minimum.basic_minimum
#print axioms MaskingTest.RandomFreeB2AAlt.Minimum.basic_minimum
```
