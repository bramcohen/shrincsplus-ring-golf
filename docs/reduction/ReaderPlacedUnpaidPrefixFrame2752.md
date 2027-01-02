# Compare placed digest frames through the first selected index

At any canonical index (i<2^{25}), use the message frame whose salt
is the source's salt at that index. The placed and reference hashes
give the same observed frame word, since the message query is
unclassified. Assume the frame is live and the placed and reference
normalized marks agree.

If the frame word picks no place, the placed signing digest and
posterior decoder both return none. Otherwise it picks a unique
place (p), which is precisely the source pick at (i). When all
earlier source picks were misses, the first-selected theorem gives
the equivalence between placed Wins at (p) and measured keep,
using a fitted trial and menu activity at (p). The existing
frame characterizations transfer that equivalence to success bits.
Both successful values are the same observed word.

This applies at every index through the first selection, including
indices where the current digest still misses. The earlier
canonical-first-frame theorem is the index-zero case, whose prior
miss premise is vacuous.
