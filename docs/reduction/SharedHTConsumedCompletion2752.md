# Transfer agreement through the consumed ordinal trace

Fix the oracle computation for the lower signing prefix, the initial
known answers from its input cylinder, and its actual finite ordinal
trace. Let (H) be the actual hash. Let (F) be the completed hash
from the bottom-up word array. A comparison of the two entire hash
tables would impose unnecessary conditions at unused packets.

Let (K) be the known table reached by a prefix of the actual
ordinal trace. Maintain two invariants:

1. Every answer in (K) agrees with (H).
2. Every answer in (K) agrees with (F).

Initially the first is cylinder agreement. The second follows by
checking the initially known packets against the completion. In
particular, a known packet outside all scheduled data and offer
assignments is kept by the fallback.

To extend the invariant, let (q) be the next unread packet and
(r) its decoded site. The computation of `nextUnread` is a pure
function of (K), so it encounters the same control path whether
(H) or (F) extends (K). All skipped earlier queries have an
answer already in (K). The installed read decoder can therefore
be compared with the completed schedule at this common read site.
Suppose this comparison proves that (F(q)) is the word at (r)
in the exchanged array. The exchange supplies that word's value
as (H(q)) because the actual trace contains the read. Learning
that answer extends both invariants.

In an induction over a fixed terminal trace one may use the
terminal exchanged array throughout. Each snoc constructor gives
one read, and the prefix ending at that read is a prefix of the
terminal trace. Consequently the membership hypothesis for the
exchange is available for that step, even though the induction
does not require equality at a site that has not been read.

Suppose the terminal known table leaves no unread packet in this
computation. By `nextUnread_spec`, every packet in the actual
finite call list is already in that table. Both invariants then
give equality on the entire ordered call list. The exact-fuel
replay theorem gives the same list and evaluated result, including
the raw compression count. This argument also covers rereads
without allocating any extra ordinal site.

The remaining signing-specific assertions are initial agreement,
exhaustion at the chosen physical endpoint, and the local
comparison between the installed decoder and the completed
schedule for the next unread packet. The local comparison can use
agreement on the previous known table as its induction
hypothesis. It does not have to assume in advance that the two
full signing runs coincide.
