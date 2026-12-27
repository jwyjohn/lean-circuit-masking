# Research notes

Date of the search: 2026-12-27.

These notes describe the literature that is related to this framework.
They are a literature search. They are not a part of the Lean library, and no theorem uses them.

## Files

| File | Contents |
| --- | --- |
| [01-formal-verification-of-masking.md](01-formal-verification-of-masking.md) | Machine-checked proofs and automated tools for masking. What is done, in which system, at which level of generality. |
| [02-conversion-algorithms.md](02-conversion-algorithms.md) | Conversions between Boolean masking and arithmetic masking from 2001 to 2026: costs, proved notions, known flaws, open problems. |
| [03-security-notions-and-composition.md](03-security-notions-and-composition.md) | Definitions of the security notions, relations between them, composition theorems, and the agreement with the definitions of the library. |
| [04-lower-bounds-and-complexity.md](04-lower-bounds-and-complexity.md) | Lower bounds and complexity results: randomness, gates, shares, registers, latency. |
| [05-candidate-directions.md](05-candidate-directions.md) | A list of possible research directions. No direction is selected. |

## Method

- Four search tasks ran in parallel, one for each of the notes 01 to 04. Each task used web search and read the pages that it could open.
- An AI assistant did the search and wrote the notes.
- Each note gives a label for each item. The label tells how the item was examined: the full text was read, only an abstract was read, the item comes from a search result, the item comes from memory, or the item is a derivation of this project.

## Limits

Read these limits before you use a statement from the notes.

- **Many primary sources refused automated access:** the IACR ePrint archive, the TCHES site, the Springer pages, the ACM library, and HAL. Thus many items come from abstracts, search results, theses, or later papers. The labels show this.
- **The notes can contain errors.** Examine each item in its primary source before you cite it. Examine the items with the labels S and M first.
- **A statement "the search found no …" is not a proof that the item does not exist.**
- **The derivations of this project (label D) were examined by hand only.** They are not machine-checked, and they are not published results.
- **The field changes quickly.** The Lean 4 work on masking started in 2026, and some repositories change each day. Do the search again before you make a claim of priority.
- The statements of open problems and the definitions are in our words. They are not quotations.

## The most important results

1. The search found no machine-checked proof, in any proof assistant, of a conversion between Boolean masking and arithmetic masking, and none of a lower bound for masking.
2. The ISW multiplication, the implications between NI, SNI, and PINI, and composition for fixed patterns have machine-checked proofs in other libraries (Lean 4 and Rocq) from late 2026.
3. The literature has no lower bound for a conversion: not for gates, not for randomness, not for depth.
4. The literature has no lower bound for the randomness of a refresh gadget, and none for an SNI or a PINI multiplication.
5. No conversion from arithmetic masking to Boolean masking has a cost that does not depend on the word size. No proof shows that this is necessary.
6. No secure conversion from Boolean masking to arithmetic masking is known with a cost that is polynomial in the number of shares and independent of the word size.
