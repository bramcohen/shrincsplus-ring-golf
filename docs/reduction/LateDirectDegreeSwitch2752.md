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
