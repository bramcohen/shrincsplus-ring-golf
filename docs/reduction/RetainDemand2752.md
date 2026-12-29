# Complete plans for packed menu requests

## Approach

Make the plan input to [the packed reader](RetainShiftPack2752.md)
optional. Keep a proposed sparse plan when its Boolean coverage test
succeeds. Otherwise construct a plan that answers every residual up
to the requested root. This gives a natural expression equal to the
row for every hint. It separates proof of coverage from the much
larger numerical evaluation of the words.

## Estimate

The [counter](scripts/RetainDemand2752.py) uses the unshifted first
roots for counts 0 through q, all later invoices at full count and
all isolated rear invoices. In each slot the two first strips share
the policy. Use degree q, dropping terminal and impossible queries.
Here a visit is one evaluation of a live nonterminal action. The
first column expands repeated calls. The second counts distinct
triples of level, residual and degree per slot. The third permits
reading lower degrees from the largest requested degree.

| q | visits | triples | level and residual pairs |
|---:|---:|---:|---:|
| 6 | 1463 | 923 | 747 |
| 12 | 205170 | 4801 | 2135 |
| 20 | 81547259 | 11469 | 3156 |
| 28 | 59863548945363 | 19284 | 3425 |

For the counter, minimum degree is zero at a stop or a zero
residual, and infinite on the empty list at positive residual.
Take one plus the smallest child minimum on a draw. On a split
take the minimum of j plus the child minimum at residual r−jv,
through the first j exhausting the residual. Larger j cannot
improve it. These are exactly the path constructors. The counter
measures calls, not run time or memory. The fallback can use up
to eight times 512 entries **per slot** and is primarily a
completeness argument. For numerical certificates prefer sparse
plans, which can also reduce the stored degree.

## Plan encoding

Let D≤31 and R≤512. The stored action for 1≤r≤R has code
(r−1)+512D, below 16384. Start with zero length and zero word.
Append an action at old length n by adding 16384^n times its
code. The previous word is strictly smaller than 16384^n by
induction. At index i<n the new quotient after division by
16384^i differs by a multiple of 16384. At index n the quotient
is the new code. Taking remainders and using 16384=2^14 therefore
preserves the old sweep and adds just this action. Its two decoded
fields are r and D.

## Proof of coverage

All levels have positive credit. For each suffix in order from
shortest to longest, visit residuals 1 through R in increasing
order. Append an action only when its residual is nonterminal and
possible at degree D. The invariant after residual r is that the
sweep has succeeded and every nonterminal possible request
through r at degree D has a stored entry of degree D.
The nine-bit memo has distinct keys r−1 for this range, so
storing preserves all smaller keys. Lower degrees are covered
because possibility is monotone in degree by the path lemma.
Terminal requests are always covered and impossible requests
need no entry.

For a draw at r every child has smaller residual, by strict
positivity of the chosen credit. Its degree D−1 uses truncated
subtraction, hence never exceeds D. For a split each child has
residual at most r and degree at most D. Even the child at j=0
uses the shorter suffix, already completed through R. This proves
the action test in both cases. For the empty suffix residual zero
is terminal and every positive residual is impossible. Induction
proves successful coverage of the root at every degree D≤31.

Use [WarmCoverage2752](../../src/WarmCoverage2752.lean) to run the
test without evaluating any row. A proposed plan can therefore
be selected or replaced before the layout and the pad are known.
The same plan covers both modes of a four-wide rear slot and all
quadrants of a two-wide slot. For a book pass take its requested
mode and degree. Agreement with itself is reflexive. The remaining
slot conditions are membership, pad, side of the schedule and root
bounds, already determined by the slot formulas.

## Proof cost

Keep the number of inserted actions, word, residual range and
suffix list symbolic. Prove the packing and sweep extension
identities once. Use induction on the residual range and on the
list. No kernel check executes a full fallback or computes a
packed tariff. The sole fixed arithmetic facts are the bit
widths. The fallback does not establish a numerical width bound.

## Individual reads

For degree n≤q≤28 set D=n or use a shared D with n≤D≤31.
Apply the coverage lemma to every shifted front slot using the
start and invoice bounds. At each grouped shift the front check
then passes for both sides, so the grouped front digit is exact.
For a two-wide rear slot the original invoice bound and the
four slot indices imply a successful rear book check. For the
four-wide slot use the same candidate plan for both modes, since
their level lists agree. Apply the coverage lemma at the actual
count of the selected rear slots. The two rear digit theorems
now apply for all supplied counts up to q, masks below sixteen,
and both component indices at most n. These equalities hold for
arbitrary hints. They require no plan hypotheses. They say nothing
about the numerical value of a sum across the remaining Walk states.
