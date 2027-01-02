# CERT.3.2.6.C — replay the installed lower heap from its issued answers

Use the existing logical lower heap transition succ and
ordered query list queries. The physical Det witness
already runs that transition and issues that list on
the installed image. To replay it with a second hash,
assume agreement only on the queries of this phase on
the reference hash.

In a seek, row, resume, or stopped phase the successor
is a function of the heap and the ledger, and the
query list is empty. In a matched phase the operands
and packet are functions of the current heap. The list
is the singleton of that packet. Its agreed answer
fixes the record, twin check or append failure, and
thus the same successor. At a tip the first packet
depends only on the current heap and its fixed inputs.
Agreement at that packet makes both executions read
the same first answer. HT0 uses it as the record and
has no second query. HT1 and HT2 form the second query
from that very answer and the fixed header and tree,
so the second packet and then its reply also agree.
The final record and twin test consequently agree.

Induct on any number of phases to replay the logical
heap and its whole trail. Agreement on the first list
fixes the next heap. The rest of the trail is now the
one from the common next heap, on which the hypothesis
still gives agreement. This proves equality both of
the phase orbit's endpoint and of the ordered trail,
without requiring the second hash to agree off that
reference trail. The same proof applies before Miss
or an offered result.

Each query in one logical phase has a corresponding
local slot ordinal. A matched emission or an HT0 tip
uses the output ordinal (active frame, occupied rank).
A double tip uses the scratch ordinal of that same
frame and rank first and then its output ordinal.
The lengths of the slot list and query list agree
pointwise by cases on the phase. A joined record that
is refused can still have consumed its assigned reply.
The target is the next reserved rank, whose completion
is a separate event. This local indexing does not
assert range or freshness of either list globally.
Those need the per-phase capacity and new-query
witnesses up to the stopping defect.
