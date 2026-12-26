# Exact coefficients for three kinds of mixed block

**Paper calculation with an integer replay.** This computes the free
rows in [Mixed](Uniform2754WorkerThreeMixed.md) with no extra helper,
one synthetic send, or one synthetic entry. It does not choose the
weights of those cases or prove that they cover a pinned experiment.
In particular, an entry here has no second spell in the block.

## Fixed target first

Take a block of four days numbered 0 to 3, a phase p and an avoidance
set S. A day in S must have no resolve. With a phase, take only S
containing p. Fix one index w of the [alphabet](../../src/Alias29Alphabet.lean)
of size R, keeping duplicate words as separate indices. Put

    L(T) = #{u : u[d] < w[d] for all d in T},    L(∅) = R.

All helpers use this same w. For one ordinary helper, mark a centered
exit by z. Start either centered or away, with an empty set T of required
rank losses. The following weights have denominator 2048 per day.
An active day has r = 1 and an inactive one has r = 0.

| From | To | Weight and test |
|---|---|---|
| center | away | 1024 if d ∉ S, otherwise 0 |
| center | center | 1024, adding d to T when d ∈ S |
| away | center | r |
| away | away | 2048 − r − 2r [d ∈ S and d ≠ p] |

On day p the [front row](../../src/Uniform2754HighSourceOrderedEventOrdFrontRow.lean)
moves the off-site resolve to the silent outcome. A centered departure
still resolves. Multiply the weight at the end of the path by L(T).
The sums by exit state give A+Bz from a center and X+Yz from away,
both over U = R·2048⁴. This counts the four turns by induction on the
path length. The single lookup of L(T) counts one helper word held for
all its tests.

For c centers and a away helpers take

    ((A+Bz)/U)^c ((X+Yz)/U)^a M(z).

Use one of these three factors.

* Ordinary has M = 1.
* A send on d has M = L({d})/R for d ∈ S and M = 1 otherwise.
* For a center first present on e, take

      M(z) = Σ_{e ≤ h < 4, h ∉ S} 2^−(h−e+1) L(S ∩ [e,h))/R
             + z 2^−(4−e) L(S ∩ [e,4))/R.

  The first sum partitions by the day of departure. Its departure
  itself resolves. The last term stays through day 3.

Each extra factor is independent of the ordinary helpers at fixed w.
Average the **product** over w. Grouping by the four integers A,B,X,Y
is valid if the sum of each marker coefficient within that group
retains its multiplicity. Averaging the marker separately would lose
the shared target.

## Applying the coefficients

For each S let h_j be the averaged coefficient of z^j. Use slots
0,…,16 and sum all degrees ≥ 17 into slot 17. To apply a shift g, dot
this vector with v(min(16,j+g)). The last two slots always use v(16).
This also applies to the g+2 shift of each single warm payment.

Sum those dots with the following signed factors, multiplied across
the four days. They are the [mask expansion](../../src/Uniform2754HighSourceOrderedEventOrdMaskCalcExpand.lean)
of the product of day prices.

| Day | d ∉ S | d ∈ S |
|---|---:|---:|
| Unpaid ordinary with miss fee f | 1 | f−1 |
| Paid ordinary | 1 | 0 |
| Unpaid forbidden | 0 | 1 |
| Paid forbidden | 0 | 0 |

Zero a paid forbidden case before dropping the phase at overflow.
For an unpaid forbidden case keep fee one there, now as an ordinary
fee. Take the slot counts and any outside factor from [Mixed](Uniform2754WorkerThreeMixed.md).

For an upper price with nonnegative v, use upper endpoints for a
positive signed factor and lower endpoints for a negative one. Add
before clipping the sum below at zero. Apply the nonnegative outside
factor with upward rounding. These operations need no cancellation
estimate. They do require valid endpoints even for coefficients too
small to affect the final rounded total.

## Size and two checks

The [replay](scripts/Uniform2754WorkerThreeMixed.py) evaluates polynomials
as integers at a power of two greater than 16 R² U²⁸ + 1. In a product
of up to 28 helper factors the sum of coefficients is at most U²⁸.
Summing the marker numerators over target indices multiplies this bound
by at most 16 R². Hence no digit carries, even when adding groups.
After shifting away the first 17 digits, reduction modulo the radix
minus one gives the exact remaining sum. Division is only needed to
write the final floor and ceiling at scale 2⁸⁰.

Two small cases detect independent errors in shorter computations.

1. Take the middle class, all days active, no phase, S = {0}, a send
   on day 0 and c = a = 0. Counting strictly ordered pairs gives
   910119 / 1445². A packed sum of two factors scaled by 2⁸⁰ each and
   weighted by the two rank counts needs **180 bits** even for this
   constant. In 176 bits the numerator at that scale wraps to
   (910119 mod 65536)·2¹⁶⁰, giving only 58151 / 1445².
2. Take the second class with only day 3 active, no phase, S empty,
   c = 15, a = 1 and e = 1. A center finishes centered with probability
   1/16 + (7/8)/2048 = 1031/16384. The away helper and the entrant
   finish centered with probabilities 1/2048 and 1/8. Thus degree 17
   has mass 1031¹⁵/16384¹⁶. Its two endpoints at scale 2⁸⁰ are 70 and
   71. A convolution stopping at degree c+a would give zero. Include
   c+a+1 for the entrant, also when folding the overflow.

## Reproduce

From this directory with Python 3.11 or later, choose a new output
directory. Omit `--output` to print the counts and digest only.

```sh
python3 -IB scripts/Uniform2754WorkerThreeMixed.py --sample
python3 -IB scripts/Uniform2754WorkerThreeMixed.py --output /tmp/mixed
python3 -IB scripts/Uniform2754WorkerThreeMixed.py --bounds \
  /tmp/mixed/ordinary.json /tmp/mixed/send.json /tmp/mixed/enter.json
```

The check uses integer cross products against the exact coefficients
and rejects missing or extra rows. A table key gives the alphabet
class, activity bits in day order, phase (null when absent), mask and
optional marker day. Each row gives c, a and two vectors of 18 integers.
Use only these keys. A send outside S uses the ordinary table.

| Kind | Tables | Rows |
|---|---:|---:|
| Ordinary | 256 | 89,312 |
| Send | 280 | 98,400 |
| Entry | 344 | 121,456 |

The 309,168 rows give 5,565,024 coefficients. The SHA-256 printed for
the ordered keys, exact denominators and numerators is
`a8324dd73aef79edb9276115ae91acebb601f88bf43b9c8b1d0f776118d8b16b`.
It is independent of the chosen dyadic enclosures.
