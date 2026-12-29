# Signer stages by tree address at 2,752

Use [the four rows](SignerRowsCover2752.md#6-image-facts-used-and-where-the-construction-can-fail)
for the paid branch of [the submitted signer](../../src/Images2752.lean).
The retry model has three lower tree searches and one owner. In
[attached](../../generators/sign_image_2752.py), the three tree identifiers
come from shifts 28, 19 and 9 of the packed place. The next path and
reveal use the selected leaf of the corresponding tree. The owner may
use the salt, digest and complete place.

For a place (a,b,c,d), run the first search at d, the next at (c,d)
and the last at (b,c,d). Each returns a success flag and a pure function
from a selected leaf to a debit and outgoing carry. Path selection and
copying marks from a completed tree require no new oracle answer. Supply
leaves c, b and a respectively. This factors out exactly the three flag
equalities and two carry equalities used by replay. There is no probabilistic
loss in the factorization. It requires only three query bounds at the table,
plus exclusion of message coordinates from the lock and the regions.

For each search, binding the pure leaf projection preserves its query bound.
Evaluation of the bind gives the same flag at equal tree addresses, and
the same carry when the selected leaf agrees too. Therefore the composed
visit satisfies the replay facts. Apply the fresh-tail stage rows and the
existing replay theorem to obtain the full cover.

The machine connection is separate. The return value 4 rejects at 0x136c.
A zero enters the layer's retry handler. Only a successful search enters
the next path. A model of retry versus issue must account for rejection
outside this two-way choice. The lower search witnesses and pair owner
finish in [the loaded visit](../../src/SignLoadedVisits.lean) concern the
actual image. The address factorization alone supplies neither these
witnesses nor the fresh-tail row laws.

## The paid tape and image exits

On a selected place the current answer of the overlay equals the just
written answer by `overlay_current`. Consequently the selected branch of
`Loop.step` runs the four stages on this overlay with its nonce. Expand
`compose_eval` once. A miss in HT2 requires the first flag false. An HT1
miss requires true then false. HT0 requires true, true, false. A retry
from the owner requires three successes followed by no output. These
four conditions imply exactly the recorded post-state, including both the
stage and the updated tape. Three successes followed by an output imply
issue. None of these implications needs a bound on the debit.

## Pair cut on the submitted image

Start with the chosen tree for the initial state of `images2752`.
The setup lemma gives a live empty history, 26 paid slots and the
execution shift from 0x1018. At each selected paid entry, 0x13c0,
charge one draw and the lower search bound. A continuing lower miss
must give the corresponding flag condition on the updated tape.
Then the paid decision just proved identifies the live retry endpoint.
A ring arrival needs room for the pair prefix and a continuation after
that prefix. These are precisely the two exits of the loaded visit.
Use the search-to-runs lemma inside `SearchTasks.remaining` at the
pair cut, then the image's `paid` theorem. The setup shift and the
paid obligation refer to the same image, mark, hash and invariant.
This construction leaves comparison of the search results with the
machine, funding and the owner continuation to the image witnesses.
