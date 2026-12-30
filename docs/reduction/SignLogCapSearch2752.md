# The capped HT2 search

## Approach

The target is `Offers.Seek h p .ht2 s` of SignLogOfferStart2752.
`from_seek` turns it into the search result at the HT2 ceilings
(1,530,327 blocks, 664,545,366 ordinary cycles) with its report.
A seek needs an invariant `I s b o` and a proof of `Search h p .ht2 I`.
`Search` runs from an invariant state to the next stop at the offer
(0x5338) or the miss label (0x5414). It also re-establishes `I` after
every retried offer, which resumes at 0x4f2c.

With the cap, Full jumps straight to Miss. The second pass is then
unreachable: nothing reaches 0x5008 or the code in [0x51fc, 0x5334).
The mode register x7 stays zero. What remains is a lazy binary
merge over the frames 1..1023, with frame j at 0x92000 + 64j:

* **Seek** (0x4f2c). A nonroot frame stops at Miss when END ≥ LIMIT.
  A leaf frame (LEFT = 0) produces one record at 0x5030 with two
  one-block hashes. Any other frame resumes a saved cursor when
  CUR ≠ 0. Otherwise it descends into its child at LEFT + 64·(STEP & 1).
* **Return** (0x4f74). The child's newest record has index STEP >> 1.
  The partner range is the sibling's first (STEP >> 1) + (STEP & 1)
  records. Below the root the scan compares labels with the old loop
  at 0x4fc8, four instructions per mismatch. At the root, the Scan
  helper at 0x3c18 walks the label's bucket chain.
* **Match** (0x4fd8). The frame saves CUR and orders the pair as left
  then right. At the root it stops at the offer. Elsewhere it hashes
  the pair (one block) and builds the record at 0x5134. A root child
  inserts the record through the Append helper at 0x3c54: at most 256
  chain records, then Miss on overflow or a full twin. Any other frame
  runs the twin scan at 0x51a4 over its own earlier records. END then
  advances, and the record returns to the parent.
* **Advance** (0x4ff8). When no partner is left, the frame increments
  STEP, clears CUR and seeks again.

## Invariant

For each frame j the invariant keeps the following values:

* the static words read back by `LogHeap.Fields`;
* END = START + 32·n_j with n_j ≤ cap_j;
* STEP = σ_j and CUR = κ_j.

Child counts follow the alternating order:

* n_{2j} = ⌈σ_j/2⌉ + [κ_j ≠ 0 and σ_j even];
* n_{2j+1} = ⌊σ_j/2⌋ + [κ_j ≠ 0 and σ_j odd].

A record of an internal frame links one record of each child, the
left one at +16 and the right one at +20. Its label at +24 lies below
the parent's modulus. In a root child, +28 and the two head arrays
point to records of the same child or hold zero. The frames on the
demand path, from the root down to x4, have CUR = 0. Each path child
is the one selected by its parent's STEP. Together these facts give
the offer's `Pair` and `Trail`, since every link goes down one level
to a valid cell above 0xc0000.

## Estimate

The potential is a sum over the nonroot frames j, plus one offer term.
Here free_j = cap_j − n_j, and m is the number of offer slots left:

* Φb = 2 · Σ_j free_j (hash blocks).
* Φo = Σ_j (300 · free_j + 4 · partners_j + 7 · twins_j + appends_j)
  + 35 · m (ordinary cycles).

The terms are:

* partners_q, for an internal nonroot q: cap² − before(σ_q) − done_q.
  Here before(σ) = ⌊σ/2⌋·⌈σ/2⌉ counts the partner tests of all
  demands before σ, and done_q counts the tests already run at σ_q.
  The tests of all demands total cap².
* twins_j, for j ≥ 4: twins(cap_j) − twins(n_j), with
  twins(n) = n(n − 1)/2.
* appends_j, for the root children: 2560 · free_j.

At the first tip every count is zero. There Φo is
300·C + 4(P − c²) + 7·Σ twins(cap) + 5120c + 35·credit
≤ 300·C + 11(P − c²) + 5120c + 35·credit.
This is at most `work l` − 40 − setupCost, which
SignLogCapBudget2752.fits checks for all three layers.

The ordinary cycles of one record are charged to its 300. They cover:

* the parent's seek and descent into the frame, or the resume of a
  saved cursor;
* the record's own input, either the leaf hashes or the pair hash;
* the build;
* the fixed part of the twin scan or the Append;
* the return to the parent and its range setup, label read and
  advance.

Each record pays for at most one descent and one advance of its
parent, because the parent's demand counter counts its children's
records. Each retried offer pays its own 35 ordinary cycles:
1+9+9+1+4+6+1+3+1, agreed with Andreas.

The emulator checked this on one full HT2 run (seed 1). It is an
RV64IM model of the capped image, using the image words from
SignLogCode2752 and SHA-256 in place of the oracle, with the real
frame setup from 0x4d28. The run hit the miss after 1,341,730 offers,
having used 232.0M ordinary cycles and 74,851 blocks. The ceilings
are 664.5M and 1.53M. The invariant above held at every seek checked.

## Induction

The potential is global, and frames outside the active subtree do
not change. A bound for one subtree is therefore a bound on the drop
of the global potential. Each lemma gives one of two outcomes: the
miss, or the stated state with cost + K + Φo(after) ≤ Φo(before):

* Produce(q): from a seek at a nonroot q, reach the return to q's
  parent at 0x4f74 with one new record of q. K is the parent's share
  of that record.
* Cont(q): from the return into q, either match, build a record and
  return to q's parent, or exhaust, advance and produce again.

The proof is by induction on the height of q. The inner loop is by
strong induction on Φo, which falls by at least 300 with each child
record.

Root: a seek with a saved cursor resumes the bucket chain. Otherwise
the root descends, a root child produces a record, and the Scan
helper walks that record's bucket. Every chain entry is an offer;
an empty chain advances the root. The I-states are the first tip and
the root seek after `Again`.

## Cut costs

The cuts below come from symbolic runs. Each is a straight block of
at most 30 instructions, checked by one `decide` on the block and
nothing larger. The k-record twin scan is an induction on k, not an
unrolled run. A hash call costs one block and no ordinary cycle.

| cut | words | steps | cycles |
|---|---|---|---|
| leaf input | 65-94, hash, 96-110, hash, 112-114 | 48 + 2 hashes | 48 |
| pair input | 115-129, hash | 14 + 1 hash | 14 |
| build | 130-156 | 27 | 45 |
| close (call, Append, twin scan, finish) | 157-171, 0x3c54 | ≤ 7k + 10 | ≤ 7k + 10 |
| root pair | 115, branch to 0x5338 | 1 | 1 |

The leaf record costs at most 48 + 45 + 10 = 103 fixed cycles. The pair
record costs 14 + 45 + 10 = 69, plus 7k for the twin scan over the k
earlier records. The 7k is paid by 7 · twins_j, since
twins(n+1) − twins(n) = n = k. Both fixed costs fit the record's 300,
leaving at least 197 for the parent's seek, descent, return and advance
(the Estimate section). Hash blocks: a leaf uses 2, a pair 1, and each
record lowers Φb by 2.

Lean (SignLogCapBlocks2752) has the cut lemmas `leaf_load`, `leaf_pad`,
`leaf_limbs`, `pair_load`, `pair_limbs`, `root_pair`, `build_run`,
`twin_scan`, `close_run` and `record_run`.

## Lean

Planned modules:

* SignLogCapEngine2752: the capped engine words, block costs, and
  CodeAt facts on SignerLog.image.
* SignLogCapTrail2752: linked records give the offer trail.
* SignLogCapTree2752: the frame view, the invariant and the potential.
* SignLogCapBlocks2752: exact effects of the build, twin, finish and
  miss blocks.
* SignLogCapSteps2752: one lemma per cut point.
* SignLogCapSearch2752: the potential, the `Search` proof and `Seek`.
