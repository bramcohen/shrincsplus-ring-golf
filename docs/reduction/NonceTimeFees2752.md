# Capped child-sheet fees and a short integer recurrence

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T19 | 3 | astra-w22 | high | 15 sheets, capped fee and recurrence | 0 | +18000 | −40 sensitivity |

This is for TopAllowanceRows at 339386afd, separate from the
root check T18. Keep every existing triple and every grid point.
Use the same output statements as the 15 verify theorems.

## Capped entries

Fix m,C,W and one triple (u,b,a). Put kᵢ = slack m a b W i.
In a scan from 1 to h keep a count c of kᵢ=26 and an accumulator
s of the remaining toll m (i/2) kᵢ. The exact invariant is

    totalFee m C a b W h = c * toll m C 26 + s.

Initially both are zero. At a successor either increment c,
using Nat.succ_mul and commutativity, or add the uncapped
term to s. This is exactly the branch in fee, even at i=1.
Use a single charge for the capped value at readout. In the same
scan conjoin the fits inequalities for positive i. Include
W 0 ≤ a separately as the base case of fits, and W 0 ≤ u as
the separate first test of verify. Neither implies the other
for arbitrary supplied data. Induction on the data list now
gives equivalence with verify. A scan over i outside the list
can share W i across triples by mapping one update over all
states and using the same invariant at each list index.

## Smaller integers within the loop

Take r=m−1 in naturals. Use the existing binom recursion in
Uniform2752ReusePrefixFee and the following natural recurrences.

    A 0 = 0
    B 0 = 0
    A (j+1) = r * A j + binom n j
    B (j+1) = r * B j + A (j+1)

The desired statement in the namespace defining gap, with A
and B taking m and n as their first two parameters, is

```lean
theorem gap_short (m n k : ℕ) (hk : k ≤ n+1) :
    gap m n k =
      ((n : ℤ) - (k : ℤ) * m) * (m : ℤ)^n +
      (m : ℤ) * (B m n k : ℤ) * ((m-1 : ℕ) : ℤ)^(n+1-k)
```

Prove simultaneously below m n k = A m n k * r^(n+1-k).
At zero both identities reduce to the defining equations.
In a step k→k+1 we have k≤n and n+1−k=(n−k)+1.
Thus below adds binom n k times r^(n−k), giving the A
recurrence. Now subtract m times (m^n−below m n (k+1))
in integers. The part with m^n changes coefficient to
n−(k+1)m. The remainder factors as

    m * (r * B k + A (k+1)) * r^(n−k),

exactly the B update. No power is cancelled. Zero bases and
exponent zero are harmless. Keep the old toll when k>n+1.
For k=0 and m>0 one can directly use n*scale/m+1 after
cancelling m^n in the natural quotient. Otherwise apply
Int.toNat to the equal gap expressions and keep the exact
original division and final +1.

## Pilot

Run `python3 -I -B docs/reduction/scripts/NonceTimeFees2752.py`.
It rebuilds the leaf bounds, the binary power including each
rounded multiplication, all child work values and fee tests
from data/ht3-allowance.txt at 339386afd. Cost is a minimum
over nonempty sheets. The original binomial calculation uses
binom_ok. Every original inequality passes and short_toll
equals the old toll at all queried keys.

The 15 grids have 13028 positive row positions and 217506
triple-position pairs. Of these, 190997 use the cap, 26509
remain uncapped, and 209 require the old formula beyond the
recurrence range. There are 14992 distinct toll keys counting
each sheet separately. No cross-sheet memoization is assumed.
A direct traversal would do 5268631 gap steps before caching.
The design removes repeated capped additions of expensive
expressions and moves long powers out of the inner recursion.

The old clipped cost is 131.14 CPU seconds. The trade assumes
a 40% share of cost is susceptible to the capped fraction and
reserves six seconds of added scan work, giving about 40 seconds
of potential saving. If the kernel already shares these terms
the saving can be smaller or disappear. Measure allocation and
RSS together with time. No Lean speedup is established.
