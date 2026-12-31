# Remove the separate both-hit execution from section 2

At 646825a43 the largest two cached-menu files together occupy
42312 bytes. SignMenuRun2752 uses the stronger walk lemmas in
both files. The following is a proposed source slice for 3.1.1.
No Lean changes are assumed.

| File under src | Inclusive lines | Removed bytes |
|---|---|---:|
| SignMenuCachedLinks.lean | 362–364, 367–396, 408–416, 430–453 | 2769 |
| SignMenuCachedRoot.lean | 363–429, 440–485 | 4959 |
| SignMenuCachedLinks.lean | 202–208, 319–327, 343–351 | 1177 |
| SignMenuCachedRoot.lean | 198–208, 347–352 | 811 |

The first two rows remove the specialized both-hit theorem and
its private proof route. The last two remove five projections
consumed on that route. Measure each row by concatenating the
listed ranges including line feeds in the original blob. The
blobs are 3802b2a5e9ec8d0aa2e4533e9ecf246138f1be78 and
03413ceeea65d205358a68d1269ec00f4c246f56 respectively.

## Why the general path remains complete

For the actual call with valid arguments and bounds, use Menu.call_walk.
The path still reaches the state before the root packet. Under both
hit tests, each halfPrice is zero by if_neg and price_hits gives
one for the whole call. The root reads the two selected links after
both side updates. Advanced.preserve still uses Cached.first_survives
for the first word, Advanced.saved uses Write.saved, and the final
frame still uses Valid.link_away. Keep all three and Hit. The general
path invokes prepare_walk, side_walk, next_walk, root_packet_walk
and answer_walk directly. The five shorter projections discard
register facts. They contribute no extra step to the general proof.

In particular do not claim call_walk implies through_cached at
arbitrary inputs. The former requires Bounds and uses the pre-root
state for the query. Deletion relies on absence of a consumer of
the stronger special-case interface. A source search finds no
through_cached consumer outside its defining file, no qualified
references to the five projections outside the slice, and no such
uses in the other two files reopening Stores.Cached, SignCachedParent
and SignMenuTipWord. Keep Menu.Returned and Menu.Returned.keeps,
which are distinct from the specialized Cached declarations.

## One replacement flag

| Row | Direction | Δ μG | Δ s | Δ B | Risk |
|---|---|---:|---:|---:|---|
| 3.1.1 cached specialization | spend | 0 | 0 | −9300 | low |

This supersedes the preliminary −7300 B flag. Gross deletion is
9716 B. Reserve 416 B for retargeting axiom prints to the five
walk lemmas and the retained link facts, and for section comments.
No time credit with the same two processes. Use this only once
and only if the starting inventory includes this slice. It overlaps
generic unused-declaration removal. Verify by a queued consumer
build and inspect all replacement axiom prints before accepting.
