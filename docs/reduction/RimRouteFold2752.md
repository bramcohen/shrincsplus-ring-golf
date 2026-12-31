# Recover the nine adaptive claim lists from sorted jobs

Use Uniform2754RimArithmeticScaleAdaptiveCompact at 315d20a4c
for 500, 501, 502, 503, 511, 512, 513, 523 and 900. These are
the nine lists used by coveredRoutes. Retain the old banks,
jobs, sorted order, verifyRoute, payload, covered and assignment
of a pattern to a TrimBlock.

## Reconstruction

On each list J used on the left of order_ok, compute sorted J.
Group each maximal nonempty run of equal patterns p, keeping
its list L of second projections in original order with all
repetitions. Output the claim

    (p, L, ShrinkEndpoints2752.build L).

Do this once per list. In particular do not sort J independently
at all 2714 access sites. Use the same constant evaluation
mechanism as for the original endpoint producer, retaining the
kernel checks of both lines and ready on the resulting lists.
The data generator can operate on the original sorted jobs even
when the kernel verifies against the bank definition through
the jobs equality.

To see that the run lengths need no witness, call the old list
of claims A. The old order_ok says sorted J = lines A. Every
old left list is nonempty and the frontPattern indices in A
are strictly increasing and below 4096. On this interval the
four Sym values encode the four base-eight digits, by the
three remainder tests of symCode. Thus adjacent patterns differ.
Induct on A. The initial maximal run in lines A consists of
exactly the first claim's left list with its common pattern,
since the next claim, if present, contributes a different first
element. Removing it leaves lines of the tail. The endpoint
producer takes the identical input including order and signs,
so each right list is recovered literally. This argument does
not require injectivity of the endpoint computation.

## Proof interface

Retain sorted J = lines A' by the same kernel comparison with
the reconstructed A'. Replace individual Certified terms by
ready A' = true. For size control take consecutive chunks of
up to eight claims and check ready separately. Concatenation
preserves ready by List.all_append. Evaluate each chunk once,
keeping line and endpoint order. In particular do not turn
the concatenation into a set. Use covered on A', rewriting by
the same jobs equality. This gives the original routes_ok
with routes defined as payload A'. The axiom reports must
still include each new proof.

For the TrimBlock uses of rightNNNN, replace the occurrence
by the second projection of the route at its ordinal in the
same support. Within a chunk use a constant offset below eight.
Use the actual pattern projection as well. The previous
paragraph proves that this gives exactly the previous Job.
Retain the original Direct.pass and link checks on these Job
values. Adjacent chunks belonging to different supports cannot
share an ordinal lookup without the support parameter.

## Size and timing

Run `python3 -I -B docs/reduction/scripts/RimRouteFold2752.py`.
SHA256 of stdout with LF is
`d1542a2b14b349669ad44e62bfc91f9875dcb9cc827617f5d2435a414891ab59`.

The [inventory](scripts/RimRouteFold2752.py) measures 926582 B
from d0 through allClaims, excluding all imports, namespace
headers and the existing proofs at the end. Of the 934104 B
in these nine S files this leaves 7522 B unchanged. There are
5172 input pairs and 697232 products in the original endpoint
builds. These same products remain. Allow 128000 B for shared
construction, chunk interfaces, changed TrimBlock references
and proof reports. For example 343 chunks at 220 B and 2714
references at 12 extra bytes leave 19972 B for shared code.

| Direction | Δ μG | Δ B | Δ s | Risk |
|---|---:|---:|---:|---|
| neutral | 0 | −798582 | +20 | high |

For a sensitivity estimate allow 5172·12 additional partition
visits at 100 μs twice and 2714 lookups at 1 ms twice, rounding
up to 20 s. Only the extra construction and indexing are
counted. This requires sharing the generated output and keeping
the kernel fingerprint and sorting checks comparable. It does
not bound memory or elaboration. Relative to removing 50% of
the same 934104 B in SourceStructure row 12 the additional
saving is at least **331530 B**. Do not count the associated
TrimBlock reference changes against a second saving.
