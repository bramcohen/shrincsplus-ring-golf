# Strict guards and normalization for a fixed string tuple

Use the notation of [InteriorStringFibre](InteriorStringFibre2752.md)
and the History definitions in Uniform2752InteriorParam{Draw,Slice,
Strict,Guard,Terminal,Check} at 5efba78c4. The two checks are
LowBillCensus §6.2.2.9.3 and §6.2.2.5.4.1.9.1.

## Exact terminal vector

For each target column t at zero, tabulate the number I(j) of center
columns with mask j and O(j) of (offset,column) pairs with mask j.
Use offsets 512,513,1024,1025,1536,1537 in that order. A column has
two Boolean turns and a key with its weight multiplicity from
[ContactsRanks](../../src/Alias29ContactsRanks.lean). Thus the two
totals are 1020 and 6120. In EarlyWords.columns, choosing the two
bits makes mid, opp, leaf and sib by the same two child operations
as End, the children being 2x and 2x+1 modulo 2049. Comparing
EarlyWords.mask with [supplies](../../src/Alias29ContactsMasks.lean)
gives in low-to-high order S, T, R or X(false), R or X(true).
Here X tests membership of the corresponding child of the target
opposite vertex in the helper middle vertex's child pair. In T
the second clause requires helper b=13 and target c=0.

Start A₀ at unit mass on zero. Each center adds A_c(i) I(j) to
A_{c+1}(i OR j). This counts every ordered center tuple once by
its final coordinate. Independently tabulate

    B₀(i) = [i=15]
    B_{h+1}(i) = Σ_{j : i OR j ≠ i} O(j) B_h(i OR j).

This counts the ordered completions by splitting off their first
element. In Cheap.guard_counts(False), the tuple of private bits
has length equal to the number already added, even if an entry
becomes zero. Its contents never affect eligibility at False.
The acceptance condition is precisely strict growth at each step
until reaching 15, where the procedure returns immediately.
There are at most four steps, and a completed union has no
eligible next mask. Thus the coefficient for c,h is exactly the
sum over targets and i of A_c(i) B_h(i), namely strictTotal c h.
Target multiplicities must be included in this sum.

At flag f=0,4 set G to the corresponding integer guard, in order,
and R(c) to guardRate g f c with g f=G. The formula is

    R(c) = Σ_{h=0}^4 strictTotal(c,h) G^h /
                       (1020^(1+c+h) h! 2048^h).

The slash applies to each summand. For each count c=0..12 the
cell index is min(c,4) and the scale S is 16^max(c−4,0).
For each integer n≥0, ceil(ceil(x)/S) ≤ n iff x ≤ nS. Thus
Cheap.terminal(G,False) takes exactly the maximum of
ceil(R(c) 2^200 / S) in each cell, with second component zero.
These are compressed (guardRate g f) and strict_terminal applies
at both flags. No assumption that the maximum occurs at c=4 is
necessary.

The [replay](scripts/InteriorStrictGuard2752.py) starts from the
165 physical weights, compares all 65 coefficients to the alphabet
implementation and all 157 compressed vectors to the strict evaluator.
It shares the child and mask functions checked above. The installed
guard range is from [InteriorEntryChecks](InteriorEntryChecks2752.md).

    python3 -I -B docs/reduction/scripts/InteriorStrictGuard2752.py

Output SHA256 including final LF is
221dddf76746de23649af39649ea54ae2c52928bf0095c865823dd3bd29ade89.

## Product check for TokenSlice.ofRecords

Fix a tuple of actual strings, an initial set of size a, and an
ordered offset list o of length h. Let u be the owner width, c the
final count and G the installed final guard. In block i let

* R_i be its joint digit mean, one shared target and the distinct
  participating helpers, including the exact mask even in a tail,
* B_i be its product of prescribed run-bit probabilities, excluding
  joining turns and the separate witness half,
* m_i be the number of extras and N_i the product of factorials of
  their multiplicities by day,
* L_i be the product of discounted ordinary root fees, excluding
  the first and the freed root,
* E_i be the product of the m_i deducted arrival numerators,
  each max(p(d)−entering−rank,0) in units p(d)=xs[d]/32.

Use F for the one first fee for the chosen class. Let T be the
indicator of consistency of the recorded target path with that
class divided by u·2^44, multiplied by 1/2 exactly in the two
all-false witness alternatives. All these numbers are nonnegative.
On a compatible tuple take

    common = (u−1)^(q−a) T 2^200 orderedCount(c,o) /
               (1020^(1+c+h) h!) · ∏ᵢ (R_i B_i / (2^m_i N_i))
    cap = F (G/2048)^h · ∏ᵢ (L_i E_i / 2048^m_i).

Here the hypotheses of the check are the TapePrice factor bound of
InteriorStringFibre and the staged matching comparison (1) of
[InteriorHistory](InteriorHistory2752.md). The first gives the
displayed common by cancelling u^q against the q owner denominators.
The fixed initial set has no binomial coefficient. The ordered
column count is a mean over 1+c+h columns, with offsets fixed,
so there is no divisor 6^h. The second gives M.total ≤ cap by
partitioning Y into the h guard positions and the extras by block.
For each extra the unit 2048 comes from matching. The unit 2
comes from its independent joining turn. The compulsory token
is a first marker already in F, outside Y.

Multiplication and the identity 2^m 2048^m = 4096^m now give

    common · cap = (u−1)^(q−a) guardCost G c o ·
      (T F) · ∏ᵢ (R_i B_i L_i E_i / (4096^m_i N_i)).

The last two factors together are the product of the sorted
StringLaw weights, placing T F at the first block only. This gives
the required price by equality for ofRecords. Equivalently use
pricedSlice with common · M.total and multiply the matching
inequality by common. Zero factors need no cancellation. An
inconsistent tuple uses the empty support case of InteriorStringFibre.
Only after this comparison does guard_sum_exact sum o, and the
initial-set sum then supplies the binomial. There is one factor
2^200 throughout. Row compression and the first-date handoff
operate on the later bounds and are absent in this identity.

The identity is conditional on the physical bounds just named.
The terminal comparison is a paper argument and direct computation,
with no new Lean validation.
