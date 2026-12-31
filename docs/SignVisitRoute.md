# Reached visits and residual compression budgets

[SignVisitPath](../src/SignVisitPath.lean) extracts a prefix from a
fixed-hash segment. `Path.execute` gives its interpreter equality for
every subsequent fuel value. A HASH step consumes the block count of
the query at that step. A closed segment has no continuation, and a
weakened bound leaves the path and its actual charge unchanged.

[SignVisitRoute](../src/SignVisitRoute.lean) specializes the three
lower tree requests to the data established by
[signer startup](SignVisitData.md). Each request carries its own count
tables, high payload and the saved records and labels from the same
chosen tree. From a selected paying PC, `VisitData.to_ring` reaches the
ring after the three successful calls, a retry for a specific failed
layer, or a closed path. The tree computations are supplied by
`Bodies`. The postcondition on a continuing path includes the actual
prefix and its charge.

[SignVisitCharge](../src/SignVisitCharge.lean) proves `charge` for a
continuation whose price depends on the number of blocks already used.
`VisitData.paid` applies it to the scan. The salt query uses one block.
If the lower trees together used j blocks on this run, the ring and
owner work can use the visit charge minus 1 minus j, even when the
lower tree bound exceeds j.

`Remaining` specifies the local hypotheses. The fee must cover the
three tree allowances and the salt query. The runs of the tree bodies,
agreement with the loop decision on reached retries, and the remaining
ring and owner run on reached successes are still required.

## First HT2 match

The [return to seek](SignVisitHT2Parent.md) follows the pair through
its first parent HASH and reads the query back from the child links.

[VisitData.to_ht2_pair](../src/SignVisitHT2Pair.lean) starts at a
live scan where the next salt answer selects a place. It executes
the one-block salt query and the zero-block opening to obtain the
paying state and the first `Request`. The chosen tree, count tables
and high payload come from the live scan. This supplies both inputs
to [loaded_pair](../src/SignRouteTipAtPair.lean).

[`VisitData.to_ht2_pair_exact`](../src/SignVisitHT2Pair.lean) keeps
the instruction and cycle counts on the same execution. The
[selected scan](../src/SignHistoryTrace.lean) costs at most 378
cycles. The HT3 opening adds at most 6,058 cycles and the
[matched HT2 pair](SignRouteTipSibling.md) adds at most 124,931,449.
Together they take at most 124,937,885 cycles, starting before
the selected salt and stopping before the parent HASH.

The same execution reaches the first matched HT2 pair at `0x50f8`
in exactly 570,416 HASH blocks. That includes the salt, 570,411
blocks for the leaf builder and two blocks for each tip. The offer
counter is still 1,328,199. The [decoded row](../src/SignHT3OpenPath.lean)
is stored at `0x2008`, the original seed words remain at 16 and 24,
and all 512 leaf exports can be read back. The bound ends before the
first parent HASH. Selecting a salt and completing the lower search
remain separate obligations.
