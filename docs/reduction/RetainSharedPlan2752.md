# Sharing a reader plan across the roots of one slot

## Approach and estimate

For each load q, use at most two degrees D, namely q and min(q,12).
Share one plan per slot and degree across masks, later selected
slots, permitted initial shifts, all widths and both radius modes.
The check in scripts/RetainSharedPlan2752.py builds plans from the
policy without evaluating any packed coefficients. Among loads 6
through 28 the 39 load-degree pairs have 18744 root requests after
taking the union within each slot, 173725 entries and a largest
single-level count of 311. At 14 bits per entry the payload alone
requires 304019 bytes rounded up, before list framing or decimal
serialization. This does not bound the memory of the packed words.

| Load | Degree | Roots | Entries | Largest level |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 6 | 209 | 1834 | 143 |
| 12 | 12 | 410 | 4196 | 247 |
| 20 | 12 | 505 | 4325 | 261 |
| 20 | 20 | 505 | 5276 | 295 |
| 28 | 12 | 583 | 4023 | 202 |
| 28 | 28 | 583 | 5229 | 237 |

## Proof

For slots zero through three take both first widths and every count
k ≤ q and shift μ ≤ min(k,8). For slots five through seven take the
invoice at q with each μ ≤ min(q,8). For slots eight through eleven
take the union of invoice roots over counts at most q, and zero.
Slot four is never a later selected slot. The allowed shifts of
RetainFrontFloor2752 are covered by these sets. Unanticipated inputs
can still fall back through RetainDemand2752.

Visit live nonterminal requests from these roots with budget D.
At a fixed level and positive residual retain only the largest
budget seen. A larger budget includes all earlier series indices,
and the single-choice requests use the same residuals with larger
budgets. The support sets are monotone. Revisit children only on
increase. There are finitely many residuals and each budget is
bounded by D. Hence the visit terminates. Single choices decrease
the residual. Series choices go to the next level. Visiting levels
in reverse and residuals in increasing order within a level thus
makes all needed children available. The independent second traversal
in the script verifies each stored request in this order, including
the root requests at the end. Pack residual r and degree d as
r−1+512d, least-significant entry first. We have r ∈ [1,512] and
d ≤ 31, giving the stated 14 bits.

## Lean cost

The plans serve as optional hints. The score does not trust them.
The existing choose guard tests coverage and constructs a fallback
on failure. The theorem replayScore_eq applies to any supplied book,
so the equality with the reference score needs no numerical check.
One can produce a single load at a time. Avoid committing all plans
or checking a 39-case table to justify the substitution.

## Using a plan

Pass a load and --lean to the script to emit a local module importing
RetainThresholds2752. The generated score theorem rewrites replayScore
at that load to the same score with the indicated hints. The front
and rear readers use their slot indices directly. The four-wide
reader uses eight plus its index. A degree for which no book is
given gets an empty plan. A rejected plan cannot affect the score
because the fallback is part of the reader definition.

A small diagnostic of the encoding is possible at load six, slot
eight. There are only two roots including zero, and 13 stored
entries with no level longer than four. For this diagnostic check
sufficient for the nonzero root with the actual list of eight fees.
The coverage scan decodes at most 13 entries, each with at most
eight requests. It never computes a coefficient. This diagnostic
is independent of the score theorem.
