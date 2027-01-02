# RP-2. Reuse coefficient vectors across runs and blocks

The positive normalized operator exposes
two additional equalities before computing
any candidate page values.

## Equal multisets of normalized rate pairs

Write E and T for the two load-coordinate
shifts of the terminal function. For a rate
pair (a,b), visit is the operator
identity + a·E + b·T. The two shifts
commute, so two visits commute by
distributivity. It follows by induction
on a permutation that schedule is
unchanged when the rate list is permuted.
A zero pair is the identity operator.

Thus a coefficient-forming key for a fixed
degree, deck and block can keep the multiset
of normalized pair types, rather than their
list order. The prefix size k and input bit
are still required for the deck and cutoff.
The window is still required for successor
positions. To recover equality of a single
coefficient from the schedule equality,
take the terminal function to be the unit
indicator of that pair of load coordinates.

For tags 0 and 2 and the supported ages,
the non-ordinary pair types in units of
1/2048 are (4,4), (0,1), (4,1), and (1,1).
An age-one nonempty last cohort starts with
(4,4), continues with (4,1) if its size is
at least two, and uses (1,1) thereafter.
For the second cohort a warmed nonempty
first item is (4,4) and the others use
(0,1). For the last cohort a warmed
nonempty first item is (4,1) and the
others use (1,1). This follows from
Packed.band, Packed.cohort and rates,
using the exact divisibility of the
denominator by 2048. The remaining
ordinary repeats are kept separately.

On the previous q=28 shaped suffix family
of 17,272 fine states, counting these
multiplicities, the input bit and k gives
6,962 coefficient groups. This is a
structural directory count. It does not
reduce the number of different successor
vectors or establish the checker cost.

## Equal operators at successive blocks

For blocks 5, 6 and 7, num is one, den is
4096 and radix is 1445. The width is the
shared width 16. The exact Direct.rate
coefficients agree because Box.family_eq
gives the same eval 16 2 in this range.
Direct.packet gives the resulting equality
for each deck sum on its supported domain.
The normalized weight factors, rates,
cut and next-state maps are identical
throughout these blocks. Consequently the
whole positive continuation operator is
the same at all three. The invoice is
zero and the tick size depends only on
degree, so the native page advance itself
is the same operator there.

For blocks 8 and 9 the same argument
works for the continuation operator
with radix 2025 and eval 16 8. Their
invoices can differ. At block ten the
advance discards the continuation.
Blocks 2 through 4 retain their distinct
ordinary rates and must be handled
separately.

For a fixed degree, the eight nonterminal
suffix blocks therefore use at most five
distinct coefficient operators. The same
claim holds for any common interval
choices built by the identical coefficient
and destination maps. Reusing the vector
does not merge the page values. A numeric
checker needs a cache or execution order
that realizes the reuse without holding
every page and every vector. Peak memory
and the surviving source are still open.
This is an equality of existing rates
and operators with no change to the final
bound or any additional byte claim.

## Share normalized coefficients across degrees

Packed.branchEq leaves a terminal denominator
depending on b and k+e+l, independent of the
ambient degree. Thus two normalized rate
multisets at different degrees give the same
coefficient vector when the deck, k, input
bit and cutoff agree. Each degree still uses
its own successor map and invoice. For the
suffix blocks the cutoff 11−k is already
independent of degree.

Using the same earlier shaped families for
all degrees 7 through 28 gives 294,256 fine
states per suffix block before degree
sharing. There are 112,578 distinct
degree-key pairs, or 39,226 multiset keys
after removing degree from the coefficient
key. For each key, sum 4(k+d+1) over the
admitted grades d, using the rate-list length
and the cutoff. The grouped position count
drops from 26,819,080 per suffix operator
across separate degree checks to 9,259,832
across shared keys. This counts potential
coefficients before zero pruning and does
not count the work to construct each entry.

One execution order processes the same
block across multiple degrees. Form one
vector per key, check the corresponding
rows of all degrees using their own
successor pages, then discard the vector.
Batching fewer degrees holds fewer adjacent
pages at the cost of additional vector
generation. Reuse between repeated blocks
requires its own cache lifetime. No grouped
dot product can be skipped merely because
the coefficients were produced together.
