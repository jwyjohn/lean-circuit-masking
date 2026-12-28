# Index of the main theorems

This file is the index for [report.md](report.md). It is a selection of 228 of the 393 public theorems of the library `Masking`.

- All names are in the namespace `Masking`. All paths are relative to the directory `Masking/`.
- Each theorem in this file is **proved**: the Lean kernel checked it.
- The words give the statement in a short form. The Lean source is the exact statement.
- `n` is a number of shares, `k` is a word size in bits, `t` is an order. A statement without a condition on `n`, `k`, or `t` holds for each value.
- The words do not give each type class hypothesis. In general, the types of values, randomness, and results are finite or have a decidable equality where the statement needs it. The words say when a theorem needs exactly one middle sharing (`[Unique κ]`) or a sample space that is not empty. Each theorem about the gadget of a general masked circuit needs `[Inhabited V]`, because `MaskedCircuit.toGadget` needs it. This includes Section 11.

## Axioms

The axioms come from `#print axioms` for each name in this file. The command ran in a scratch file on 2026-12-27.

| Code | Axioms |
| --- | --- |
| PCQ | `propext`, `Classical.choice`, `Quot.sound` |
| PC | `propext`, `Classical.choice` |
| PQ | `propext`, `Quot.sound` |
| P | `propext` |
| none | The theorem does not use an axiom. |

Result for the 228 theorems: 210 have the code PCQ, 5 have PC, 4 have PQ, 2 have P, and 7 have none.
No theorem uses `sorryAx` or an axiom outside the trust policy.

The library has 393 public theorems with a source position.
A second scratch file collected the axioms of all 393. None uses an axiom outside the policy.

## Selection rule

The index has all public theorems of these groups:

1. The theorems of `Masking/Gadgets` about a named circuit (`xorGadget`, `addGadget`, `refreshMasks`, `fullRefresh`, `iswMul`, `domAnd`, `goubinB2A`, `goubinA2B`, `goubinSNI`, `bczB2A`) or about a cost function (`bczOps`, `bczRand`, `bczGates`, `coronOps`, `coronRand`).
2. The theorems of `Security/Composition.lean`.
3. The theorems of `Security/Relations.lean` about NI, SNI, PINI, or probing security.

From the other files, the index has a selection of the principal properties.
The 165 public theorems that are not in the index are of these types. A scratch file made the list of them.

- Definitional lemmas and `simp` lemmas, for example `Gadget.obs_apply`, `countOps_gate`, `xorSum_succ`.
- Closure properties and order properties, for example `IsBigOAtTop.trans`, `IsXorLinear.comp`, `AgreeOn.symm`.
- Rules for one builder operation or for a change of the builder state, for example `Word.run_xor`, `Word.Step.trans`.
- Intermediate lemmas of the security and correctness proofs, for example `sameDist_pi`, `ISW.run_pairs`, `ISW.trace_body`, `BCZ.select_local`.

## 1. Main results

These rows are a selection. They occur again in the sections below.

| Name | File | Statement in words | Axioms |
| --- | --- | --- | --- |
| `simulatable_iff_exists_simulator` | `Security/Simulatable.lean` | For an inhabited type `V`: an observation is simulatable from `S` if and only if a simulator gives the same distribution. The simulator gets only the shares in `S` and a random value of the type `R` of the gadget. | PCQ |
| `IsNI.isProbingSecure` | `Security/Relations.lean` | NI for `t` and an encoding that is private for `t` give probing security for `t`. | PCQ |
| `IsSNI.isNI` | `Security/Relations.lean` | SNI for `t` gives NI for `t`. | PCQ |
| `IsPINI.isNI` | `Security/Relations.lean` | PINI for `t` gives NI for `t`. | PCQ |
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
| `Simulatable.bind` | A second stage that uses only the first observation keeps simulatability. | PCQ |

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
| `IsPINI.isNI` | PINI for `t` gives NI for `t`. | PCQ |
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

File: `Complexity/LowerBound.lean`. These theorems are general. No theorem gives a lower bound on the smallest cost of a concrete function.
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

## How to check this file

Write a file with these lines for each name and run `lake env lean <file>`:

```lean
import Masking
open Masking
#check @bczB2A_isSNI
#print axioms bczB2A_isSNI
```
