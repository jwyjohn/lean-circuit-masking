# Review of the fifth pass of P5

## Verdict

Pending examination.

## Findings

| Severity | File and declaration | Evidence | Proposed correction |
| --- | --- | --- | --- |
| Misleading | `Compression.lean`, comment above `compression_le` | The theorem has no width hypothesis and proves its four bounds for every `n`, `k`, `q`, and `d`. The comment says `k = width n q d`, which describes one substitution used in the report and excludes valid applications at other widths. | Replace the comment with `For every working width k, the costs satisfy the following bounds. Substitution of k = Compress.width n q d gives the certified-width estimate.` |

## Checked and found correct

## Improvements

## Not examined

## Sources

## How to check

## Deviations from the rules

None.
