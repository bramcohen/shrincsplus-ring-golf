# MorePairs and the Flex client

| ID | Stage | Owner | Evidence | μG | Raw Lean B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.MP | 3 | astra-w17 | More section of PairProposals2752 at dd04890f1 | 0 | 116213 to 4063 | 0 |

This overlaps W19.10 entirely. If the old 79568 planned bytes are still
present, the retained source leaves 75505 bytes of potential savings.
No additive saving or timing credit is claimed.

Run `python3 -I -B generators/MorePairs2752.py out` from the repository
root with a fresh output directory. The pinned input at cee444f0a and
the two output SHA-256 values follow.

| File | SHA-256 |
|---|---|
| Original MorePairs | cf218ddf68917d1c9e746ae76e1fe5f7aebcbf6684c28310c65b37a78fb5fb8a |
| Retained MorePairs | d512ab35e3a136633c4feed91e91035a2dbd488b2df60a7a105c9fd2983de97e |
| Optional MorePairsAudit | e9d3e9a5b590ed5c9a4040ac4350e5a132f5915ae729069d06e037a9a8cd3f9e |

The optional importer carries ProductRow, count, rows and the exact
checked theorem. Each length is q−1, so every j+1 is at most q and
PairJoint.choose_ok applies. Computing the binomial coefficients
independently recovers the 31 totals from 575 four-component products.
The check does not establish a physical probability bound.

At cee444f0a Flex.left uses MorePairs.charge, and gain checks nine
windows. The other qualified uses in CombinedPaths, Partial and Plan
also read charge. All rows of indices and totals, rates, charge,
the nine-window fits test, Left including combined, bridge, and the
complete statement and proof of fromIsolatedAndPairs are retained
verbatim. An axiom report for bridge replaces the relocated checked
report. Flex is unchanged, SHA-256
`d1db3a99ba8391e190d0e35f3e00b941103754cf39fd88858e70d696e37e830b`.
