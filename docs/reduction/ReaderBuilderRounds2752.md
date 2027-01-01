# Retain the actual reference node at every saved round

W21.150 follows NonceBuilder2752 and NonceUpperMarks2752 on 374dddb96.
For layer l, tree word t, leaf f, chain d and earlier endpoints es
let M(k,X) be the evaluation at mixed r H of chainL for these data,
starting at k with rounds l − k transitions and node X.

For ViaMarks l h flag d k s u, take PacketAt and live s X, in-range
tree, leaf and chain, Scheduled r H h, and Listed for this chainL.
Prove simultaneously

* live u (M(k,X).getLastD 0),
* M(k,X).getD (rounds l − k) 0 = M(k,X).getLastD 0,
* when flag = 0, every j with k ≤ j < rounds l has MarkRead at
  slot l d j in u for M(k,X).getD (j − k) 0.

At the end M is [X]. At next use PacketAt.turn and Listed.turn.
The reference answer agrees at precisely this step. Induct on the
remaining turns at k+1 with the resulting live node Y. Evaluation
of the bind gives M(k,X) = X :: M(k+1,Y). The tail starts with Y,
including the singleton case, so taking the last element ignores X.
Both index shifts use getD_cons_succ. At j = k instead use turn.saved
and MarkRead.save at X, followed by rest.frame with earlierMark.

For Body, take the ViaMarks path at k = 0. The three parts of the
last live node pass through the register preservation to Endpoint,
giving EndRead under either flag. When flag = 0, at j = rounds l
use the second assertion and effect.value. For smaller j use the
third assertion and effect.frame. Move both by out.bank to obtain
the entire reference mark sequence at the actual chain exit.
