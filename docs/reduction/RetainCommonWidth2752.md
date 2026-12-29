# Closing one width with a common denominator

This step connects the [common sweep](RetainCommon2752.md), the
[factored tariff](RetainFactored2752.md), the
[seven nonzero pieces](RetainWidthProof2752.md) and the
[refined targets](RetainRefinedCaps2752.md). Keep the input books,
thresholds, width and load symbolic throughout.

## Exact identity

Write $U$ for the last row unit including the grid factor. Let $c$
be the product of the six unit ratios converting a first-block mass
to the seventh-block denominator. Each ratio is positive, so $c>0$.
Let $N$ be the unscaled direct numerator at position zero. Let $M$
be the ordinary mass at block seven applied to the final continuation
with the direct flag off. The direct contribution has denominator
$U$ and the ordinary contribution has denominator $cU$.

Substitute the tariff identity once at function type. Its guarded case
uses the rank-linear menu identity and the scaled tariff identity with
$a=q-b-s$, $L=b-p-D$, $z=h-(q-b+p)$ and $o=s+p$. The guards give
$a+o+z=h$, $D+a+o+L=q$ and $z\le L$. The menu vanishes above
$D+i$ for fresh count $i$. Thus truncation in the scaled identity
loses no terms. The last ceiling is the same on both sides. The
fallback case agrees by definition. Substitution in the cached plan
then uses the plan equality without expanding any transition.

In the direct term expand the four counts with total at most $q$,
followed by three tags bounded by one and the corresponding count.
The concatenation identity turns each loop into a sum, and evaluating
a singleton gives the product of the coefficient and the unseen
price, including when the coefficient is zero. This is $N$ by the
initial charge identity. For the ordinary term one needs equality
against every test function, so substituting the final price yields
$M$. The common score is therefore exactly $cN+M$. Replacing any
low price by its [trimmed version](RetainSmallFees2752.md) preserves
the identity by the support lemma, applied before the two list sums.

## Inequality

Suppose the natural certificate gives $cN+M\le cT$, with $T$ the
floored target for this width. In the forward bound the last of
eight pieces vanishes and the other seven are bounded by the
two charges above. Hence their combined charge satisfies
$$
 N/U + M/(cU) = (cN+M)/(cU) \le T/U.
$$
Multiplication by the nonnegative width and unit factors preserves
the inequality. With $A$ the width atom times the pooled count,
$d$ the width denominator and $t$ the tick allowance, the only
remaining comparison is $10^9 A T\le t d U$, which follows from
natural division. The product inequality holds also when $A=0$.
Sum the three inequalities and apply the separately supplied bound
of the joined contribution by the subtotal.

## Cost before checking

There are 25 theorem declarations across the factored score, refined
caps, width bound, common width, seventh list, trimmed price and
terminal list files. In these proofs the seven direct loops require
seven applications of the concatenation identity and one singleton
identity. The forward sum uses one final zero and a symbolic sum
over the other positions. The tariff identity requires one guard
split, one support bound and one rank distribution. All three are
independent of the number of table entries. Leave the ordinary
population, ledger, fees, widths and their denominators as expressions.
No numerical menu, rank, mass or transition table is reduced here.

The only closed sum needed for the cap statement has 28 terms.
After putting them over the common denominator $10^9$, at most
69 width ticks and three positive earlier allowances are added.
The running numerator is bounded by the total 114847216979, less
than $2^{37}$. Loads one and two contribute zero. This is a small
arithmetic check independent of all score data. For one load,
applying the three width hypotheses requires exactly three uses
of the division bound. These estimates cover the symbolic bridge.
They give no runtime bound for constructing the separate numerical
hypotheses.

## Keeping the comparison independent of the plan

To keep casts away from the full score expression, first prove for
variables $a,b,u$ with $u>0$ that $10^9 a\le bu$ implies
$a/u\le b/10^9$. Cross multiply once and cast the two products.
Then prove the price bound for any natural $m\le T$ by using
monotonicity of $A m$, the target inequality and the previous
three-variable lemma with $u=dU$. The ordinary and common sweeps
both apply this same bound. The former substitutes the sum of
the two integer charges after combining two equal denominators.
The latter substitutes $T$ itself after the positive multiplier
has been cancelled. This separates the two casts from all plan
definitions and uses a single instance of the positivity proof.

The equalities of divisors are essential here. At position zero
the deck uses the last row unit, and at block seven the number
of remaining rolls is zero. Rewrite those two indices explicitly
before any comparison of rational expressions. For equal denominators
use the existing mass-price identity. For unequal denominators keep
the multiplier outside the row unit and use the same two index
equalities. This takes one deck rewrite and one zero-roll rewrite
and does not require reducing any wave or tariff values.
