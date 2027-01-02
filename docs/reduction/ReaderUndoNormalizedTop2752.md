# The placed inverse reconstructs the installed top pair

Fix an ordinary installed hash (H) and raw coefficients (r).
Let (u) be `UpperWalk.undo r H D` on a domain covering the bank.

On classified queries, `UpperWalk.undoPlaced` recovers (H)
from the placed inverse. On an unclassified query in the finite
domain, the inverse table stores (H) at that same address since
`unmove` is the identity there. If the query is outside the raw
coefficient request family, installation leaves that stored reply
unchanged, and so does placement.

It follows that the two mixed top-leaf builders have the same
oracle function. At a classified query the mixed functions use
the recovered physical reply, and at an unclassified query both
use the raw coefficient component. This gives the same top
triples for the placed inverse and for (H).

The common top scan reads unclassified tree queries. They are
within the domain by bank coverage. Their tree classification
excludes raw coefficient requests. The placed inverse therefore
recovers the answer of (H) at each visited scan query as well.
Apply the mixed-leaf and retained-scan comparison to obtain
identical normalized top pairs.

The conclusion compares the placed inverse to the original
installed background (H). It needs no equality between the
placed inverse and its own unplaced reference on actual
classified packets.
