# Transferring projected launch markers at 2,752

## Approach

Use [PlayerResidual §§3–4](PlayerResidual2752.md) and
[ReaderPath §4](ReaderPath2752.md). The projection at p keeps
the exterior, coins and all installed answers outside Vₚ. For
each witnessed place, choose one supporting sample and its
designated first launch. Transfer its physical prefix to the
given extension before testing usability there. Compare the
service only on a usable extension and only until the start
of the designated sign.

## Size check

One sign has at most 26 positions. Each reached sign supplies a
block of B = 26 · 119808 = 3115008 star queries, enough to pay
119808 per position. A middle hit pays for one place using one
middle slot. The cap of 2^40 signs implies an absolute limit of
26 · 2^40 places even for unusable extensions. The usable bound
is tight when every reached block pays for 26 distinct places
and every remaining place has its own middle slot.

## Physical prefix

Represent a state by the entire physical configuration, including
the public continuation and counters. One tick either requests
an answer or uses no answer. Given the state and that optional
answer, the next state is deterministic. Halted runs may stutter.
Suppose a witness and an extension have the same initial state
and the same answers outside Vₚ. If the witness makes no request
in Vₚ before tick n, induction gives equality through n. The
inductive step uses the request in the witness state, then the
equal optional answer. No restriction applies to requests at n
or later.

At n read the marker as a place, sign ordinal and position within
the sign. The last two fields belong to Fin (2^40) and Fin 26.
Assume that each pair of ordinals determines at most one place
in an execution. All projected witnesses now have markers on a
single physical run, so the map from places to pairs is injective.
The witnesses may use different supporting samples.

## Service prefix

Use a relation at physical tick i and service slot j. Initially
the two computations are related. At a related pair before the
start of the designated sign either a middle slot at p has been
found or the next physical tick relates to some later or equal
service slot. This allows an arbitrary number of inserted queries
and also ticks with no service interaction. Induct to the start of
the sign, carrying a found middle slot unchanged. At the start
of the sign the corresponding padding block has to be present
unless a middle hit already paid.

For the usable count take the disjoint sum of middle slots and
pairs of a reached sign and a position. Each middle slot decodes
to one place. The physical uniqueness condition applies to every
reached sign. Thus the assignments are injective even when
different witnesses take different alternatives. The blocks can
be specified by starting indices in the common service sequence.
If earlier starts plus B are at most later starts and every block
fits, then adding offsets below B gives distinct star slots.
Summing the usable and unusable inequalities gives the required
population bound.

These statements leave the machine checks of request avoidance,
marker numbering and the local service simulation to the caller.
The assumptions concern prefixes. They require no agreement after
the designated marker.

## Matching the service counts

For a slot on the serviced walk, use the decoded place of its query
if the slot witnesses `Mid`, and no place otherwise. The query is
unique because the run state is a function of the slot index. Thus
the occupied middle slots count exactly `middleCount` on usability.
Use `Star` for the star predicate, so the star slots likewise count
`starCount`.

For a sign with its block in the real walk, compare that walk with
the serviced walk at every index in the block. At any disagreement,
`first_diff` gives an earlier differing step from equal states. A
done step is identical and `diff_ask` forces the query to be fresh.
If each such difference before the block ends decodes to a middle
hit at p, the place is paid by that slot. Otherwise all block
queries agree. This comparison uses the real walk of the extension
itself. In particular it does not compare the two service tapes.

In `Machine.walk_total`, the remaining local comparison condition is
`WalkData.Before`. It supplies an active sign, the real star interval,
and `OnlyMiddle`. The latter explicitly requires equal sign steps on
matching prefixes and, for a differing fresh query, a middle hit
decoding to the place. Strong induction limits both obligations to
prefixes agreeing at every earlier slot. A done step agrees by
`diff_done`. The identity of the two walks at a single later state
would not on its own give agreement of their earlier prefixes.

[The finite checks](scripts/reader_marker_2752.py) compare 972 prefixes
after a single omitted-coordinate substitution and check 729 slot
assignments on two signs with three positions each.
