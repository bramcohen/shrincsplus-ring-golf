# Shared Late page indices for capped coordinates

The shaped Late.direct evaluator uses a final count `z` on ages one
and two that is a multiple of four or the remaining capacity.
Using `z` itself as a common dictionary key across loads retains
many distinct capped values that perform the same role. This note
gives a single indexed representation of this case. It changes
neither the recurrence coefficients nor the time order.

Fix the age, channel flag, `k,x,y`, and tag bits. Put
`c(n) = n - k - x - y` on the valid load domain
`k+x+y≤n`. In age one, `y=0`. For
`0 ≤ z ≤ c(n)` with `z=c(n)` or `4∣z`, use the code

```
Capped                   if z = c(n)
FourBlock (z / 4)        if z < c(n).
```

Decode `Capped` as `c(n)`. Decode `FourBlock i` as
`4*i`, with domain `4*i < c(n)`. The strict inequality
makes the codes disjoint when the capacity is itself a
multiple of four. For valid concrete states, decoding after
encoding is equality by the capacity case or exact divisibility.
For valid codes, encoding after decoding is equality by the
strict comparison and integer division. The per-load map
is therefore a bijection, including capacity zero. Age three
and pooled states keep their existing coordinates.

Let a branch produce `z = min c(n) (up4 v)`.
If `up4 v ≥ c(n)`, choose `Capped`.
Otherwise choose `FourBlock ((v+3)/4)`. The same
substitution proves that decoding gives the original branch
coordinate in either case. This applies to both `moved`
age-one and age-two formulas in `LateDirectJumpRun`, as
well as the explicit age-one `back` formula. To use this
mode in a shared successor directory, store the union of
codes supported by the loads of that group and check the
per-load domain before a lookup. The decode happens with
that load's `n`. Thus a code can share storage without
requiring a future transition or its tariff to be equal
across loads. Closure of the concrete transition support
implies closure of the coded support by mapping every
concrete required successor. Conversely a missing coded
successor is missing from every directory intended to cover
that branch.

Example. At loads 21, 22 and 23 with `k+x+y=4`, the
three capacities are 17, 18 and 19. The numeric dictionary
keeps each of those three values for capped branches. The
coded dictionary keeps one `Capped` entry. A load whose
capacity is 16 uses the same `Capped` entry, while a load
with capacity 17 can also refer to `FourBlock 4`. The
two labels cannot be identified, because they decode to
different states at load 17.

A shared numerical page must still dominate every normalized
load-specific value decoded from a code. The action of rate
lookups, shifts and normalization uses the actual load and
decoded coordinates. Simply reusing one load's concrete
value or one list of nonzero transitions would need a new
simulation theorem. The count of shared storage keys does
not cut the number of local inequalities checked. The size
budget stays inside RP-2 and the change to the claim is zero
if the existing upper bound survives.

## Finite shape inventory

I enumerated forward fine-state labels from every opening origin,
with the existing Python `carry` from
`Uniform2754WorkerThreeLateSat.py`. This is a state-layout screen.
At a parent with old `k,x), enumerate each destination joined
count `J` from old `k` through `n-x`, restricting to
`J≤10` after the opening. Enumerate outgoing origin
`s≤min(J,10)`, both flags, and both new first tags.
Apply the actual carry to generate age, tail coordinates and
remaining tags. Count only fine labels here. The required
positive-support closure in the Lean checker is still open.

Apply the capped code on pages two through ten. On page one
keep the concrete fine keys. In this enumeration the page-one
coordinate `z` is always zero at the ages where capped coding
would apply. A cap tag would then separate some equal numeric
keys without saving storage. Count page one separately for
each of the three widths and the following fine pages once.

| Loads | Fine states stored separately | Shared concrete keys | Shared keys with capped coding |
| :--- | ---: | ---: | ---: |
| 28 only | 131,988 | 131,988 | 131,988 |
| 7 through 9 | 175,452 | 87,884 | 76,516 |
| 7 through 17 | 889,820 | 179,628 | 99,436 |
| 18 through 28 | 1,292,444 | 217,776 | 131,988 |
| 7 through 28 | 2,182,264 | 305,776 | 131,988 |

For the full group the uncoded and coded counts on page two
are 6,456 and 2,708. They are 35,948 and 15,764 on page three
and 37,172 and 15,764 on page ten. The shared fine dictionary
with this representation only needs as many entries as the
largest load in this screen. This gives a storage estimate
distinct from the gain of sharing width suffixes. It has no
implication about which common numerical envelopes fit.

At load 28 the screen has 1,056 fine keys on page one,
2,708 on page two and 15,764 on each subsequent page.
The page-one count is 36 below g6r7's 1,092 analytical
allowance. Use the larger allowance for a Lean memory
estimate until the opening support is proved against the
implementation. Pool state, origins, indexing metadata,
bit size, dependent per-load checks and temporary kernel
values are outside the table. No booked byte savings or
Lean build.

## Composition with exact tag erasure

The tag-erasure quotient in `LateShapeBounds2752.md` at
`6abb36245f4d123e8819f99da78313bd55306241` composes
with the capped index. For a fixed load, first apply the
tag quotient with its concrete invoice premise. Then encode
the aged count coordinate. The latter step is injective on
concrete count coordinates at that load, so an established
tag equality continues to justify one local check per
tag class. Capping must be decided after testing eligibility
in decoded coordinates. At page ten use the existing
terminal key `(k,r)`, and code `r=n-k` as a cap in
that separate key space. Pool and noneligible fine entries
can still share their terminal key at the same load. The
eligible detailed windows retain their complete coordinates.

Extending the forward shape screen with those exact quotient
rules and pool indices gives these numbers. There are three
width copies of page one and one suffix copy. Openings are
excluded.

| Loads | Separate keys after tag erasure | Raw union after tag erasure | Coded union after tag erasure |
| :--- | ---: | ---: | ---: |
| 28 only | 101,368 | 101,368 | 101,368 |
| 7 through 9 | 139,522 | 68,730 | 60,450 |
| 7 through 17 | 698,066 | 136,466 | 77,326 |
| 18 through 28 | 997,226 | 164,916 | 101,368 |
| 7 through 28 | 1,695,292 | 229,812 | 101,368 |

At load 28 the count of 101,368 agrees with g6r7's
101,563 after allowing 36 additional page-one keys in
each width and restoring its 29 openings per width. On
the full group, pages two through ten in the coded union
have the same counts as load 28. The same caveats on
per-load comparisons, transition support and the invoice
premise apply.
