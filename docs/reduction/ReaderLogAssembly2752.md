# Failure-log reader assembly at 2,752 bytes

This is a guide to the interface between [Reader completion](ReaderCompletion2752.md),
[Reader service](ReaderService2752.md) and [Reader path](ReaderPath2752.md).
The construction is conditional. In particular, it needs the single-pair
placement and joint observation laws, the local exchange, and the path bound.

## Which experiment is paid

Use `SignerLog.sub` for the win event, the domain, the call to
`machinePrograms`, and both projections of the installed experiment.
[ReaderLog](../../src/Uniform2752ReaderLog.lean) defines `logDomain` as
the union of the bank book and the domain of these programs at the given
adversary. This includes every bank query needed by the installation.
The key and verifier images are shared. The sign program is the one
with the failure log.

## One index for both projections

Write J for the two 128-bit halves. For each exterior w and pair j,
a nonempty finite fibre C(w,j) supplies a base sample x(w,j,c).
A completed copy is an exterior together with a choice at **every**
(w,j). At pair j the lookup reads the one choice at its own exterior
and j. No product of the fibre probabilities appears in a hypothesis.

For `completedReader` in
[ReaderLogCompleted](../../src/Uniform2752ReaderLogCompleted.lean)
the placement law identifies the base distribution for each fixed j
after averaging over the exterior and that one choice. The reference
pair (0,0) chooses the index type of the base replica. The source map
reindexes the copies separately at each pair. The destination sample is y w j c.
For each pair j, its law averaged over the exterior w and completion c
must equal the law of

    installBase D σ sites (readerKey j.1 j.2) (x w j c).

This is [PreservesInstalled](../../src/ReaderDestinationMatch2752.lean).
The service tape belongs to the exterior, so it can exchange words
with the free cells under this joint average. The
[grid matching theorem](../../src/ReaderDestinationGrid2752.lean)
supplies one permutation of the completed population preserving j.
The source comparison continues to use the original placement.

The per-key loss and joint single-message tail enter only the
[destination comparison](../../src/Uniform2752ReaderLogDestination.lean).
The reader compares the original failure-log win probability with
FAILURE plus the bias factor times the normalized destination indicator
sum. All three evaluations use the supplied loss test on the same
oracle as the corresponding installed trial.

## Pricing the source

The usable predicate on the exposed source key must equal keep(w).
This identifies the fraction of inactive completed copies with the
prepared lost mass. For each usable key k, supported tag b and atom y
the [source proof](../../src/Uniform2752ReaderLogSource.lean) requests

    Pr[key = k, tag = some b, obs = y]
      ≤ (if tagKey b = k then w(b) else 0) · Pr[atom at b = y].

The probability on the left averages over j, exterior and the one
selected choice. Apply `atom_count` and the representation of the key
law to get the per-key histogram. This comparison remains valid on
empty fibres. Pricing the histogram includes four launch fees on a
usable copy and one unit on an unusable copy. Canceling their common
finite expectation gives exactly the source field of `GridBounds`.

## What the service computes

The action uses the annotated history after removing four launch
entries. Missing observations save ticks. Framed queries, signs and
ordinary repeats have zero fee. Every suffix request at the padding
address pays the floor fee before checking the cache. An uncached seed
form also pays the floor fee. The [path fee](../../src/Uniform2752ReaderFee.lean)
contains those two counts, the low and high input fees, and the live
middle count times the inflated ceiling. The two floor counts are
disjoint because padding cannot be a seed form.

For a linked terminal, [Route](../../src/Uniform2752ReaderRoute.lean)
requires a first read of its predecessor in the annotated history.
For a three-stage chain it also requires the initial predecessor in
the strictly earlier history at the middle read. The list is newest
first. Checking both witnesses against the final history without the
second restriction would allow the wrong order.

Each saved read fixes the successor address through its response.
The [first index](../../src/Uniform2752ReaderRoute.lean) is
unique because the address stays cached. If two charged terminals
share a predecessor, iterating the successor index by the shorter
distance reaches a charged terminal. If the distances differ, that
same index is a zero-cost intermediate step on the longer chain,
a contradiction. At equal distances the terminals coincide. Thus
the [prefix argument](../../src/Uniform2752ReaderRoute.lean)
never spends a saved tick twice.

## Finite check of chronological order

Run `python3 -I -B docs/reduction/scripts/reader_log_assembly2752.py`.
The [check](scripts/reader_log_assembly2752.py) enumerates six reads
with replacement from seven addresses. Two possible first reads lead
to the same tip. Two others lead to the same middle key address and
then to the final key address. The check compares the selected witness
with all available paths, verifies the prefix inequality after every
step, and tests that a repeat cannot repair an out-of-order chain.

Of 117,649 walks, 79,387 have maximum cost one, 32,202 reach cost two
and 6,060 reach cost three. The extra example of length seven includes
both merges. The check exercises ordering and disjointness only. It
does not establish the single-pair distribution or the path bound.
