# Interior signer imports after the quote and packet cuts

Continue [SignerFrontier2752](SignerFrontier2752.md) with the
remaining independent portions of SignerBypass2752 at 090ff7f46.
The first group uses the owner sources at 03d41de2c and the second
uses the child sources at 46a9729c4. Only import lines change.

For each surviving client replace each direct edge into the selected
set by all first surviving names on paths through that edge. Take
the union with the client's other direct edges. Recursion terminates
by the import order. A path ending at a survivor splits into segments
with surviving endpoints and removed interiors. Each segment has a
new edge. Each new edge in turn stands for an old path. None of the
selected names is a root. Consequently the reachable set loses
exactly the selected names, provided the clients still elaborate
without the intermediate declarations.

| Group | Removed | Clients | Planned B | Import increase B | Conditional saving B |
|---|---:|---:|---:|---:|---:|
| Owner | 24 | 22 | 41,834 | 783 | 41,051 |
| Child | 6 | 4 | 15,827 | 281 | 15,546 |

Run `python3 -I -B docs/reduction/scripts/SignerInterior2752.py DIR REPORT`
with the same inputs as SignerFrontier2752. It lists the actual
replacements on the planned graph and checks the two set equalities.
The 28 lines have SHA256
`502e52db0ee2e06cea66c8cfc58c6c280b8a59a7817e55a5e55c130ab6c7dde2`.

Keep all modules in the repository. Nine further importers on the
owner branch are outside this frozen graph, including SignLogIndexedPrice2752
and SignLogOwnerPaired2752. A linked route reaching any of them must
reprice the surviving dependencies. Preserve new direct imports in
SignLogA5History2752 and SignLogA5Joint2752. Retain ReaderOwnerReady2752,
HonestSuccessExec, PaidAbsolutePrices, PaidRetry2752 and
SignLogIndexedBootReturned2752. Do not subtract PairWide a second
time or add any other credit from 10.10.46. No CPU or μG change.
