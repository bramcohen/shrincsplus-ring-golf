# Child slots of the lower heap: statement

Piece D of the round outcome in `SignLogInstalledGridLowerSetup2752.md` §2. It supplies the
caller's child trail at a root hit, the one named hypothesis of `Outcome.stop`
(`SignLogHeapRootOffer2752`). This note fixes the statement only; the proofs come after review.

## The predicate

`ChildSlots l H` is a property of the logical heap alone. `Realizes` ties every record of `H` to
memory, so no machine clause is needed.

    ChildSlots l H :=
      ∀ a, 2 ≤ a → a < count l / 2 →
      ∀ k (hk : k < (H.frame a).recs.length),
        ∃ i j, i < (H.frame (2*a)).recs.length ∧ j < (H.frame (2*a+1)).recs.length ∧
          ((H.frame a).recs.get ⟨k,hk⟩).left  = (recAddr l (2*a) i).truncate 32 ∧
          ((H.frame a).recs.get ⟨k,hk⟩).right = (recAddr l (2*a+1) j).truncate 32

In words: every record of an internal frame `a` (not the root frame 1, not a tip frame) names an
occupied slot of its left child frame `2a` in `+16` and an occupied slot of its right child
frame `2a+1` in `+20`. Tip frames (`count l / 2 ≤ a`) are not constrained. Frame 1 has no records
(`Realizes.root`).

## Where it is established

At the root start `H₀` (`SignLogHeapStartSeek2752`) every frame is empty, so `ChildSlots l H₀`
holds vacuously.

## Preservation, per rule of `Traverse.succ`

Each obligation reads: if `Real c t` (the phase realization the step rule starts from) and
`ChildSlots l c.H`, then `ChildSlots l (succ l I h c).H`. Only the match and append rules add a
record to an internal frame. Every other rule keeps the record lists of every frame or changes
only `link` and `tag`, which the predicate does not read.

| Rule | Heap change | Why `ChildSlots` is kept |
| --- | --- | --- |
| seek: full, tip, row | none | same heap |
| seek: descend | `H.descend` changes `active` only | record lists unchanged |
| tip | `H.tipped`: appends `tipRec` to the active frame, a tip frame (`TipAt.tip`); a twin gets `flagged` (`link` only) | tip frames unconstrained; lengths of other frames unchanged |
| row (`2 ≤ active`): advance or hit | `H.advanced`, `H.cursored`: `restate` changes `step` and `cur` only (`restate_recs`) | record lists unchanged |
| root row | `H.advanced` or `H.cursored` | record lists unchanged |
| matched, `4 ≤ active` | `H.matched`: appends `pairRec l H li ri v m flag` to frame `a = active`, with `left = (recAddr l (2a) li).truncate 32`, `right = (recAddr l (2a+1) ri).truncate 32`; a twin is `flagged` | new record: `MatchAt.hli`, `MatchAt.hri` give `li`, `ri` in range; old records: `left`, `right` unchanged by `flagged`, and child lists only grow |
| matched, `a = 2, 3` with `Fresh` | `H.appended`: same `pairRec`; the bucket's last record is `linked` (`link` only) | as above |
| matched, not `Fresh` | none (stops) | same heap |
| resume | `H.popped` changes `active` only | record lists unchanged |

The one cross-frame point: appending to frame `a` never shortens a child list, and a record of
frame `a/2` only names slots of frame `a` that already existed. So old records stay valid
(lists only grow; `List.set` keeps the length).

The matched obligations need `li < length(frame 2a)` and `ri < length(frame 2a+1)`, which are
the fields `hli`, `hri` of `MatchAt`. That is the matched-phase realization, already part of
`PhaseReal`. No new phase clause is needed.

Over a whole search, `DetPhases.run` gives `Real` at every configuration on the trail, so
induction on the step count gives `ChildSlots l ((succ l I h)^[m] c).H` for all `m ≤ n`. After a
resumed offer, the heap is unchanged (`again_seek`), so the invariant carries across rounds.

## What it gives: the trail at a root hit

    trail_of_slots (r : RootHit l I H t) (cs : ChildSlots l H) (p : Place) :
      ∃ pairs, Trail p l pairs t

Here `Trail` is `Attached.Route.LowerCall.Trail` (`SignRouteOfferFrame`). Proof plan:

* Put `D = depth p l` and `R = route (lower l) (row p l)`. The frame at level `j` along the route
  is `f j = (2^(D+1) + R) >>> j`. Then `f D ∈ {2,3}`, `f j = 2 * f (j+1) + bit j`, and
  `2 ≤ f j < count l / 2` for `1 ≤ j ≤ D`. Check per layer: HT2 and HT0 have `D = 8`, `R < 512`
  and internal frames below 512. HT1 has `D = 9` with `R = r < 960` and internal frames below
  992, or `D = 8` with `R = r − 480 ∈ [480,512)` and level-1 frames in `[496,512)`.
* `pairs D = (x17, x18)`. These are slots of frames 2 and 3: the drawn and partner slots of
  `RootHit.partner`, ordered by `step % 2` (`RootHit.slots` refined to `j = 2` for `x17` and
  `j = 3` for `x18`).
* `pairs j = children t (chosen (j+1))` for `j < D`. `Lower.children` reads the dword at `x+16`,
  that is `RecAt.left` and `RecAt.right` (the dword is 8-aligned because `recAddr` is). By
  `ChildSlots` at frame `f (j+1)` both are slots of frames `2 f (j+1)` and `2 f (j+1) + 1`.
* `Cell` (`0x80000 ≤ x`, `x + 24 ≤ 2^24`, 8-aligned) and `lists` (`0xc0000 ≤ x`) hold for every
  occupied `recAddr` (`rec_toNat`, `lists_fit`, `lists_low`, `lists_align`, `Realizes.room`).

The tip records at level 0 are only required to be `Cell`s. Their payload (leaf number, nonce,
two output words) is the later extension for the selected subtree (opp) comparison and is not
part of this statement.

## Named inputs

None beyond the step rules' existing realizations. `ChildSlots` is satisfiable: `H₀` satisfies
it, and every heap reachable by `succ` from `H₀` satisfies it by the table above.
