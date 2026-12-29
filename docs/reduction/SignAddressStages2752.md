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
