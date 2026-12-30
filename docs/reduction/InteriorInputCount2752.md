# Distinct inputs in the frozen 2,752 plan

## Approach

Project a rate input to its first five fields, in declaration
order (u, q, e, j, triple). This is a lower bound on the number
of different inputs, so comparing functions such as tariffOf
is unnecessary. The count script reads the base-six plan through
the existing plan reader, including its digest check.

## Estimate

The 3,825 groups generate 9,704 bands and exactly **9,704**
different projections. The 198,664 ordinary slots therefore
remain unchanged by equality caching. At 4.5 seconds per band
this costs 12.13 hours before key modules. Omitting triple
would leave 6,054 keys, including 3,650 pairs, but this changes
the direct allowances and the endpoint of the front interval.
It cannot establish equality of the inputs.

## Proof

Each group has a different (u,q,j,triple) by the nested
enumeration. Within a group the menu is strictly increasing.
Restricting to entries below q and then appending q preserves
strict increase. Thus each added e gives a different projection.
Merging the tariffs updates only tariffOf, so this argument
also applies after merging. Equality of records implies equality
of all five projections, proving injectivity on the band indices.

Run `python3 -I -B docs/reduction/scripts/InteriorInputCount2752.py`.

## Common prefixes and ordinary calls

Try sharing at the granularity of one slot, then one flag.
Use the 48 actual tariff values, with equality of the complete
Python tuples. For a positive basic value and total rational
allowance a before transport, store the integer

    bias = ceil(2^25 a) + 2^20 − 1.

For zero basic use the sentinel 0. With transport T the
positive case gives floor((bias + T)/2^20), since T is an
integer. Thus equal keys suffice for identical site rounding.
The endpoint of the last ordinary window is 44.

At an early slot t the sites t and t+1 are positive exactly
when the basic values are positive. No direct allowance has
started yet. The two-bit count determines the outgoing vector
even when the charge changes. Use identifiers 0, 1, 2 for
the three counts. The special slot j has identifier 0. For
early charges use t and the prefix of biases through t+1.
All earlier vectors agree because each count is determined
by the corresponding two sentinel tests.

At an ordinary slot t use t, tariff, the ten biases and the
last up to 19 vector identifiers. Every incoming index lies
between t−19 and t−1 inclusive, or is negative and yields a
zero vector. Hence equal keys give equal site values, equal
price calls and equal outgoing vectors. Assign each such key
a fresh identifier starting at 3, reusing it on equality.
This proves sufficiency inductively without asserting that
different identifiers produce different vectors.

For a single flag, replace vector identifiers by zero at
disabled blocks before comparing. The flag is then no longer
needed because all effects of its bits have been applied.
This comparison does not account for accidental equalities
of rounded outputs. In particular the raw bias keys alone
are insufficient to justify reuse.

| Calculation | Occurrences | Distinct keys |
|---|---:|---:|
| Early charge prefixes | 140,976 | 5,104 |
| Ordinary biases with slot and tariff only | 198,664 | 100,873 |
| Ordinary slots including incoming vectors | 198,664 | 194,036 |
| Individual flags after disabling rows | 1,589,312 | 1,392,953 |
| Complete sequences of vector identifiers | 9,704 | 9,704 |

Even free indexing of the masked keys would eliminate only
12.35% of ordinary calls in this scheme. Some are already
shared by the existing flag classes at blocks zero to two.
The large reduction in early prefixes applies to two-site
charges which never call the tariff evaluator.

Run `python3 -I -B docs/reduction/scripts/InteriorPrefixCount2752.py`.

## Actual numeric equality at price calls

The structural comparison is deliberately conservative. Replay
the entire plan with a wrapper around the ordinary price call.
First intern equal tariffs as above. Store the tariff identifier
and all ten rounded inputs as eleven unsigned 16-bit integers.
The packing checks the range, so the key is injective and
Python set equality compares all its bytes. Retain the reference
price for every call, including hits, to avoid changing the
forward selection. This measures the possible reuse by a cache
of whole price calls with arbitrary sharing across bands.
It excludes sites, transport tables, fronts, guards, early and
terminal charges, and the cost of proving cache hits.

The replay gives **1,041,457 distinct calls in 1,589,312**
(65.53% distinct). At a nominal 7.9 hours, scaling the entire
run by this ratio would still give 5.18 hours. This optimistic
model assumes uniform cost and free global cache hits. In fact
even a hit needs all ten inputs. Using the measured 3.94 s
and 1.89 s at 34 and 8 ordinary slots as a two-point fit gives
1.26 s per band plus 0.079 s per ordinary slot. Scaling only
the latter term gives about 6.25 hours, before load keys. These
are estimates. Neither calculation establishes a lower bound
on a different arithmetic implementation.

Run `python3 -I -B docs/reduction/scripts/InteriorPriceCount2752.py`.
