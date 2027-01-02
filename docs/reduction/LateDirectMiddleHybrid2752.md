# RP-2. Keep the cheap middle grades in deck-first evaluation

The current grouped checker uses a separate upper formula
at grades j = 6,…,10. It can keep that formula and use
the shorter deck-first contraction only at j ≤ 5. This
preserves both existing one-sided bank comparisons.

## Exact reuse within the middle upper expression

At j ≥ 6 the depth is one. The destination descriptor
therefore fixes the last count and the remaining fine
lookup coordinates are the output flag, s, and one of
two raised tags. A reset envelope may read the existing
warm representative if its `ResetBound` is proved. It
may also take the maximum of the two covered successor
ticks for each output flag and s. The latter choice
supplies the pointwise bound used by `Middle.pooled_bound`
directly and can use `Matches` for both original keys.

For fixed `(j,i,k,descriptor)`, compute one pooled-bank
dot using this reset envelope. It has `2*(j+1)` entries and
is independent of the source rate multiset. The only
remaining source-specific multiplier is the degree-d
coefficient of the diagonal upper schedule, where d=j−k.

After the componentwise maximum in `Diagonal.lift`, the
four non-ordinary pair types fall into two diagonal
types. In units of `1/2048`, pairs `(4,4)` and `(4,1)`
become hot diagonal pairs, and `(0,1)` and `(1,1)`
become cold diagonal pairs. Keep the ordinary count
separate. These three counts determine the symmetric
schedule coefficient exactly. Indeed its univariate
polynomial is `(1+H*S)^a * (1+C*S)^c * (1+F*S)^f`,
where H, C and F are the hot, cold and ordinary rates.
Expanding the factors gives its exact grade coefficient
as the convolution of the three binomial coefficient
sequences scaled by their rates. Keep the ordinary count
separate even when its rate equals another type.

The pooled-bank dot already performs the binomial
combination of the deck across the split e. Multiplying
by the diagonal grade coefficient and applying the
original grade denominator therefore reproduces the
existing normalized middle upper. A switch to the
maximum of both fine successors preserves the one-sided
proof using its termwise reset coverage. The contribution
may increase, so the final root check still matters.

The original fine-bank upper remains available at any
middle grade that needs it. All choices compare to the
same original grade contribution, and their positive
sum supplies the same local quotient boundary. High
and invoices remain separate.

## Structural cost of choosing middle everywhere available

On the same tighter quotient directory as the deck-first
paper, count the first and second products as before at
j ≤ 5. At j ≥ 6 count `2*(j+1)` once per distinct middle
destination key and one product per distinct middle key
with its symmetric rate counts. This uses exact equality
of the middle expression on any next-page values with the
same reset lookup.

| Directory | Fine deck products | Fine schedule products | Middle bank products | Middle schedule products |
| --- | ---: | ---: | ---: | ---: |
| n = 7,…,28 | 34,279,760 | 16,954,492 | 1,436,512 | 2,083,680 |
| n = 28 | 2,098,528 | 1,019,380 | 114,532 | 168,014 |

That gives about 54.75 million scalar products for these
four contractions across the family, before zero pruning.
The corresponding n=28 count is about 3.40 million.
The numbers exclude construction of grade coefficients,
reset maxima, root and high terms, invoices, accumulation
and kernel overhead. They assume the use of the middle
upper at every available grade. A mixed schedule has to
price any selected finer grades and pass the original caps.
