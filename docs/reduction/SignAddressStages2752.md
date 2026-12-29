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

## Recording a stage without repeating its oracle calls

Use the finite [machine run with a stop](../../src/Uniform2752KeygenLaunch.lean)
on the signer image. A lower tree retains marks for a selected leaf.
The choice of which marks to copy may change stores inside the tree.
To keep the leaf out of the flag calculation, run the search at a
representative leaf, recording its answers, and replay at the selected
leaf by pure evaluation from those answers. No additional oracle call
is made by the replay.

The exact obligation for this reduction is inclusion of the selected
run's queries in the representative run's queries, plus agreement of
the two flags. Induct on the representative oracle computation. Each
query updates the saved function at one argument, preserving every
already correct answer and adding the current one. Repeated queries
are allowed. Induction also gives identical compression counts and
query confinement. If the selected run uses only those arguments,
agreement of evaluation follows from the query confinement lemma for
oracle programs. These are pointwise statements at one tape.

## Concrete run on the submitted signer

Fix the scan template returned by setup. Use a saved answer function as
the carry and a successful final machine state as output. This allows
reconstruction of the selected marks without passing the whole machine
state through the replay equations.

* Initialize the paid registers at 0x13c0 with the place coordinates and
  bitmap pointers. Store the salt and four reply words, and use the
  proved 310-step decoder expression to reach 0x1b48.
* For HT2, HT1 and HT0 normalize the unselected lower coordinates, salt
  and digest to zero. Reconstruct any earlier path on the incoming saved
  answers. Run the current segment of the actual image up to the first
  miss, reject or completed reveal. The reveal endpoints are 0x1e00,
  0x1f64 and 0x20ac. Record new answers on top of the saved function.
  Debit the compression count of the current segment only.
* For the owner restore the actual salt, digest and all four coordinates.
  Reconstruct up to 0x20ac using the saved answers, then run the actual
  image to the retry join or halt. Only a successful halt yields output.

This is an oracle program, with no probability estimate from its
definition. Its single-run limit is the contest cycle limit. On an
unreached path there is no new oracle call. A reject, fault or exhausted
segment does not count as a success. The interpretation of those cases
in the physical proof needs a separate exclusion or loss argument.
For the normalized runs one must prove address and query agreement with
the actual paid run. A recorded tape only justifies replay on queries
it covers. The comparison with live visits, including template stability,
is an additional obligation.

## Replay from image traces

The three region bounds can be stated on the lists of actual queries
of the representative runs. Induction on a run gives query confinement
from list containment, including the empty list for an unreached stage.
Recording preserves this confinement. The flag and carry equations then
follow by projection at equal addresses. Thus the only localization
inputs for replay are the three trace containments at the retry table
and exclusion of message coordinates. The final cover also needs the
stage rows for the very same program and frame.
