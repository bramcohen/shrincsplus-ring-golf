# Four-root header and layout costs after 58 bypasses

Update 7.10.1.7 after 7.10.1.12 at 32769899c. Use the 58 names
from SignerBypass2752.txt at 090ff7f46. The following stage 2
measurement estimates replace the unpruned SH and IN2 estimates.
The proofs of the scoring rules are on paper, the cuts are unvalidated.

| ID | Owner | Stage | Risk | Evidence | μG | Source Δ B | CPU Δ s |
|---|---|---:|---|---|---:|---:|---:|
| W22.SH1 | astra-w22 | 2 | low | NonceSignerHeaders2752 8b8e4c06a module docs | 0 | −294981 | 0 |
| W22.SH2 | astra-w22 | 2 | med | same, declaration docs | 0 | −113227 | 0 |
| W22.SH3 | astra-w22 | 2 | med | same, joined opens | 0 | −14000 | 0 |
| W22.SH4 | astra-w22 | 2 | med | same, relative opens | 0 | −13000 | 0 |
| W22.SH5 | astra-w22 | 2 | med | same, shared autoImplicit | 0 | −50000 | 0 |
| W22.SR | astra-w22 | 2 | high | NonceSignerRuns2752.py below, incremental to SH | 0 | −83458 | 0 |
| W22.IN2 | astra-w22 | 2 | high | NonceIndent2752 c8cd36270 on survivors | 0 | −127819 | 0 |

SH totals 485208 B. With SR and IN2 the combined estimate is
696485 B. Without bundling omit SH5 and SR. No new import or
time credit. No new security assumption. Do not add the 58-file
saving if already in the baseline.

## Reproduction

Use python3 -I -B on scripts/NonceSignerHeaders2752.py with the
original manifest followed by the bypass list. For NonceIndent2752.py
insert PROJECTION before that list. The SH1–5 tails after restoring
the 100 largest per category are 294981, 113227, 14480, 13370 and
55590. Keep the old caps including the 3510 B charge within SH5.
IN2 is half of 255638 B. Recheck the final order and clients after
bypass. IN1 is unchanged at 108904 B in S.

Run scripts/NonceSignerRuns2752.py with manifest.tsv, window117.tsv
and the bypass list in that order. It verifies both frozen digests
and the permutation, filtering the list without reordering. For
each bundle take a contiguous run of k files with matching initial
namespace and matching final named end. Share their common prefix
of whole eligible open and option commands. Leave remaining commands
inside their individual sections. The automatic implicit option
participates in prefix matching but contributes no bytes. Retain
exact maximum recursion and heartbeat settings. For a namespace
line of length n including LF the closing line costs n−6. Thus
the gross equals k−1 times the priced prefix length including
the namespace, plus (k−1)(n−6). Charge 12(k+1) for section and end
pairs even if the individual pairs could reuse existing wrappers.

Let D(i) be the maximum net for the first i members of a window.
Take D(0)=0. For the last member either keep D(i−1) or append
an eligible final run to the best shorter prefix. This exhausts
all disjoint contiguous choices by the last run, and appending a
run cannot affect earlier choices under the section isolation
assumption. The calculation needs no change to the order.

| Run limit | Runs | Members | Net B |
|---:|---:|---:|---:|
| 5 | 448 | 1302 | 220917 |
| 10 | 412 | 1304 | 233224 |
| 20 | 404 | 1305 | 237391 |

Take half of the limit-five row rounded down, then subtract the
entire 27000 B for SH3 and SH4. In combined mode replace those
two edits by run sharing. Leave any residual open edits unpriced.
Check that namespace closings really match, no scoped command
escapes, private names remain distinct and opened names resolve
identically after bundling. Revert failed runs. Remeasure after
changes to wrappers, ordering, retained consumers or import visibility.
Require full elaboration, axiom checks and kernel replay. Guaranteed
credit before validation is zero.
