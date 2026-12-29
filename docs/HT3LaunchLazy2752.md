# Lazy HT3 partner search and insertion

[Group.Lazy.Entry.run](../src/HT3LaunchLazyExecute2752.lean) executes a
draw at any nonroot join frame in either 2,752-byte image. It starts
on return from a child or at seek with a saved CUR. All label tests
and [pair packet words](../src/HT3LaunchLazyResult2752.lean) refer to
memory at entry.

| STEP | Draw | Eligible partners |
| --- | --- | --- |
| `2*k` | Left slot `k` | First `k` slots on the right |
| `2*k+1` | Right slot `k` | First `k+1` slots on the left |

[Layout](../src/HT3LaunchLazyRow2752.lean) relates these addresses to
the child STARTs. A child return starts at partner zero. A live CUR
starts at partner `seen`, which can equal the exclusive end. The
search proves which labels differ before the first match. Exhaustion
increments STEP, clears CUR and returns to seek without a HASH.

A match keeps STEP and saves CUR one slot past the match. The handler
hashes the ordered pair, appends the record, scans for twins, advances
END by 32 and returns to resume. `Returned.next` proves the updated
layout with a strictly shorter suffix. `Returned.keep` covers memory
outside the HASH buffer, the two changed frame words and the output
list through the new slot. Both outcomes preserve the signer mark bank.

## Costs and premises

Let `r` be the remaining partner count, `i` the number skipped before
a match, and `n` the old output length. Add the entry cost to the scan
and, on a match, the insertion. Only insertion adds a HASH block.

| Segment | Instructions | Cycles |
| --- | ---: | ---: |
| Child return through drawn label | 16 | 16 |
| Live CUR through drawn label | 25 | 25 |
| All partners missed | `4*r+5` | `4*r+5` |
| First equal label | `4*i+9` | `4*i+9` |
| Insertion | `43+scanSteps v n` | `190+scanSteps v n` |

Here `v` is the state before the twin scan, whose cost is at most
`7*n+5`. The general result uses the loaded image, a live heap, aligned
record spans and the [current output bounds](../src/HT3LaunchLazyTable2752.lean).
It requires the node link and caller modulus to remain installed.
The caller still needs to establish the child lists and available output
space on each future draw.

## Loaded example

[emit128](../src/HT3LaunchLazy1282752.lean) identifies the exact
[previous pair cut](HT3LaunchAfterAppend2752.md) by determinism.
On a frame 64 miss, frame 128 now returns with END `0x3c3070` after
52, 54 or 55 more instructions. On a match, crossing from tip 520
and inserting tip 521 takes 111 instructions. Both return at
`0x13c4` in keygen or `0x5a84` in signing.

[Lazy.keygen and Lazy.signer](../src/HT3LaunchLazyLoaded2752.lean)
reach 380,740 cumulative HASH blocks. Signing retains 389,340 marks.

| Loader | Maximum instructions | Maximum cycles |
| --- | ---: | ---: |
| Keygen | 29,278,128 | 87,100,656 |
| Signing | 31,228,120 | 89,051,884 |

## Third HASH after the frame 64 comparison

[Advanced.third](../src/HT3LaunchLazyCalls.lean) identifies the query
in this transition for both loaders. On a miss it reads pair 128 at the
entry state. On a match it takes 39 ordinary steps to frame 521, then
reads the fresh tip with nonce zero. The frame word for a tip precedes
the addition of the nonce and high limbs.

| Frame 64 | Third packet | Frame word | Low 12 bits of the three packets |
| --- | --- | --- | --- |
| Match | Tip 521 | `0x93100` | 512, 256, 256 |
| Miss | Pair 128 | `0x10003200` | 256, 512, 512 |

`Advanced.tags` combines the [first two calls](HT3LaunchAfterAppend2752.md#ordered-hash-calls)
with this one and reads the tags on the serialized one-block queries.
`Advanced.clean` carries a path predicate accepting both tags back
through all three calls. As for the first two, connecting that predicate
to the status route and proving that the route accepts the tags remain
separate steps.
