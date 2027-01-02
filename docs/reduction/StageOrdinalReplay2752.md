# CERT.3.2.6.C — causal replay of a scheduled request prefix

Fix a deterministic initial cursor state, a next-request
operation `next : State → Option (Query × Rank)`, and an
answer transition `advance : State → BitVec 256 → State`.
A state can include the cached reads and all pending cursor
information. Reconstruct it from the observed answer history
using List.foldl advance initial, then apply next. This is a
causal stepReq for ordinalCouple. It reads no answer at a
future request before deciding its query and rank.

Let state and site be the physical states and scheduled pairs
on a prefix of length L. Assume the initial state is the
specified initial cursor. At t < L assume next (state t) is
some (site t), and state (t+1) is advance (state t) with the
original answer z₀ at the query of site t. Also assume that
different indices below L have different queries and
different ranks. The physical model discharges these premises
on the prefix before the first repeated read or exhausted
target rank. Cached reads belong to the deterministic
transition and do not contribute a request in site.

Induct up to L on the forward coupleRun. At step t retain

* Fold of its observed history equals state t.
* Its stopped flag is false.
* Each used query is the first coordinate of site k for some
  k < t, and each used rank is the second coordinate of such a
  site.

At zero the lists are empty. At an active step the fold
invariant gives the requested pair, and injectivity excludes
both used lists. The source word is z₀ at that query by
coupleRun_unused. Hence the swap appends the exact physical
answer to the history. List.foldl_append and the supplied
transition give the next cursor state. The two cons operations
extend the used-list witnesses by the current index.

Now for any horizon T ≥ L and t < L, apply
ordinalCouple_active_eq to the active t-th swap. The final
ordinal word at the rank of site t equals the physical word
of site t from z₀. This covers the priced old-horizon prefix
even when the same exchange continues to the enlarged
failure horizon. The statement leaves the later execution
unconstrained. To instantiate it for the installed heaps,
construct the actual next and advance with the preserved
cursor and cached reads, and prove the four prefix facts from
the local transitions.
