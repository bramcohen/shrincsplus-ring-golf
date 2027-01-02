# RP-2. Switch degrees between LateDirect certificate pages

The cross-degree order allows an exact small-degree prefix
to enter a larger shared suffix. The earlier lattice shape
has an explicit lift for the clipped last count, so this
switches at a page boundary without searching for an
endpoint predecessor that produced the same state.

## Lift a shaped state

Let n ≤ N and fix a state in the earlier lattice directory
for a page at or after block two. Keep degree-independent
coordinates and all tags. At ages one and two set

```
z_N = min(N − (k+x+y), up4(z)).
```

Both terms are at least the old z by the lower count bound.
The lifted last count is either a multiple of four or the
new cap, so it is in the endpoint lattice. The age-one
y restriction and the age-two count and tag restrictions
are preserved. At age three retain z exactly because that
directory keeps every allowed last count. In the opening
directory retain all counts, with z already zero. At pool
states retain the count and flag. The lifted state is
related to the original state by `LateDirectEarlyDegreeOrder2752`.

On the same degree this lift is the identity. A multiple
of four is fixed by `up4`. A capped nonmultiple rounds
up and is cut back to the same cap. The lift also composes
across intermediate degrees. In the age-one and age-two
case the intermediate z lies between z and `up4(z)`.
Throughout this interval its upward rounding to a
multiple of four is still `up4(z)`. Thus lifting again
uses the same rounded value and the final cap. The other
ages and pool states use the identity on their coordinates.

## Check pages at a sequence of endpoint degrees

Choose a degree `N_b` for each checked page, with
`n ≤ N_b ≤ N_(b+1)`. At current page b apply the exact
normalized transition at degree `N_b`, including its
exact clipped successors. After the transition lift
each destination from `N_b` to `N_(b+1)` before reading
the next tick. The local invoice bounds all original
invoice terms related to the current endpoint state,
using the earlier zero-invoice rule or a checked late
invoice envelope.

For the proof, relate the original degree-n state to the
current endpoint state. The cross-degree transition lemma
gives related low successors at n and `N_b`, and matching
pool successors. The lift puts the latter endpoint states
in the next directory and only increases the last count.
Transitivity gives related successors at n and
`N_(b+1)`. The backward induction hypothesis therefore
bounds each original continuation term. Together with
the invoice and exact quotient check, this bounds the
current original tick. Root origins use identical
coordinates and retain their original weights and caps.

In particular each problematic degree may retain its own
opening pages and switch to a shared endpoint only where
the root cap passes. The wider continuation begins at the
same page and with the same installed deck. The proof
uses the earlier coarse lattice. A tighter directory
requires a separate closure proof for this lift or must
add the needed lifted representatives. Price feasibility,
surviving source and kernel cost remain open.

## Lift on the tighter candidate lattice

The smaller candidate directory uses the last-count set
`Tail_n(h) = {min(n−h,4*j) | h > 5 or 4*j ≥ 10−h}` with
`h = k+x+y`. When h ≤ 5 a capped cell can lie below
`10−h`, so the coarse lift could produce a disallowed
uncapped cell at a larger degree. Define

```
ell(h) = if h > 5 then 0 else up4(10−h)
R_h(z) = max(up4(z), ell(h))
z_N = min(N−h, R_h(z)).
```

Then `R_h(z)` is an admissible multiple of four in the
definition of `Tail_N(h)`, so z_N belongs to that set.
It is at least z. If z is already an admissible multiple
of four, R_h(z)=z. If z is a capped value, lifting
within the same degree cuts R_h(z) back to z. This proves
identity on the tighter directory. For composition,
R_h is monotone and idempotent. An intermediate lifted
value is between z and R_h(z), so applying R_h to it
again gives R_h(z). The final cap then yields the same
direct lift. The age-three last-count constraints only
weaken with degree, and its block-two zero-last-count
condition persists, so the identity works there.

For a quotient directory, first apply the lift to the
original state, then read through the checked canonical
lookup. Canonical representatives can change when a
larger z changes invoice eligibility. Apply the order
to original states and use `Matches` to transport the
bound through the canonical lookup.
