# HT1 join prices at depth 5

[Uniform2752JoinPrice.lean](../src/Uniform2752JoinPrice.lean) checks the
modulus-32 join with 140 entries on each side and up to 344 requested
outputs. `HT1.row` identifies the row in the [public cap tables](../src/Uniform2752JoinTails.lean).
The [shortage certificate](../src/Uniform2752CapsHT1.lean) for that row
bounds the chance of running out of pairs. Here the question is how many
calls the join makes, including when both lists run out.

For 1 ≤ z ≤ 1 + 1/300,000, a price k means **E[z^calls] ≤ z^k**.
The join's own reads have price 219 at full demand, even though an
individual scan can read all 280 entries. `HT1.read_moment` covers all
345 demands. Some values of `HT1.reads` are

| Requested outputs | 0 | 1 | 50 | 100 | 200 | 300 | 344 |
|---|---|---|---|---|---|---|---|
| Price of the reads | 0 | 18 | 90 | 123 | 170 | 206 | 219 |

## Including both children

The parent draws two fresh uniform lists of labels in `Fin 32`. The
children run on separate uniform tapes independent of the parent and of
each other. For each requested prefix length j, `Fits` asks for a bound
on that child's exponential moment. Different prefix lengths can use
the same tape within a child.

After s reads, the left child has supplied ⌈s/2⌉ entries and the right
child ⌊s/2⌋. Conditioning on the parent lists, `separate` bounds the
moment by averaging z raised to the bill
W(s) = s + A(⌈s/2⌉) + B(⌊s/2⌋), where A and B are the child prices.
The two children can have different cost functions and prices.

* `HT1.with_caps` accepts constant upper bounds a and b for all prefixes
  through 140, giving 219 + a + b. Two bounds of 159 give 537.
* `HT1.with_tiers` gives **516** if *each* child has price at most 147
  through 112 outputs and at most 159 through 140. This deliberately
  charges 147 even for an empty prefix. The increase of 12 is paid
  only if that child supplies its 113th entry.
* `compose` accepts any two monotone tables. It works for every modulus
  d > 1 and every total input length N, provided W(N) − W(0) < 300,000.

## Checking the prices

For positive demand t and p possible pairs after s reads, set v = (d−1)p
and δ = max(0, p−d(t−1)). For p > 0, the one-sided variance bound gives
probability at most v/(v+δ²) of needing another read before the cap.
`weight` rounds this up in units of 2⁻²⁴. It uses probability 1 for
p = 0 and probability 0 for a zero demand.

[Pair.ex_used_le](../src/Alias29PortPairStop.lean) multiplies each upper
tail by W(s+1) − W(s) and sums to the cap. This yields a bound B on the
mean increase over W(0). With M = W(N) − W(0), the geometric sum gives
z^w − 1 ≤ w(z−1)z^w for 0 ≤ w ≤ M. Hence z^w ≤ 300,000/(300,000−M).
Using this in the first inequality and applying Bernoulli's inequality
gives price W(0) + ⌈300,000 B / (300,000−M)⌉.

At full demand the read calculation uses W(0) = 0, M = 280 and
B = 3,667,955,210 / 2²⁴. For the two tiers W(0) = 294, M = 304 and
B = 3,720,019,658 / 2²⁴. Both prices are checked in the kernel. Run
`lake build +Uniform2752JoinPrice` and inspect the tables in Lean with

```lean
import Uniform2752JoinPrice
open Uniform2752.JoinPrice
#eval IO.println (toString ((List.range 345).map HT1.reads))
#eval IO.println (toString ((List.range 345).map (price 32 280 (bill HT1.tiers HT1.tiers))))
```

The [short branch](HT1TreeCost2752.md#exponential-price-of-the-short-branch)
uses these tiers at positions 30 and 31. `JoinPrice.Raw.compose` extends
the calculation to raw draws reduced modulo 32 and then prices the
parent with modulus 131. Applying the result to the signer still requires
list availability, freshness, the surrounding service costs and the
compression blocks per call.
