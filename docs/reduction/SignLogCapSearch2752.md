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

Potential, with cap_j − n_j free slots in frame j and m offer slots
left:

* Φb = 2 · Σ_j (cap_j − n_j).
* Φo = L · Σ_j (cap_j − n_j) + 4 · (remaining partner tests)
  + 7 · (remaining twin tests) + 2560 · (free root-child slots)
  + R · m.

The partner tests for the pair below frame q total cap² in the
alternating order. The twin tests in a frame of capacity c total
c(c − 1)/2, so a sibling pair costs at most 11·cap². Removing the
root pair gives 11(P − c²) with c = 10,988. The resume from a retried
offer back to the next offer costs R ≈ 35 ordinary cycles: the root
seek, the saved cursor, one Scan call, orientation, and the offer
branch. Each record costs about 150 linear cycles, counting:

* its descent;
* its construction, including the leaf or pair input and the reduced
  limbs;
* its return;
* the parent's range setup, match or advance, and next seek.

With L = 230 and R = 40 the initial potential is at most
11(P − c²) + 5120c + 230C + 40M = 643,100,000-ish less than
`work .ht2` + 206M. The exact constants come from the symbolic
block costs. They must satisfy L·C + R·M + 40 + setupCost ≤ 764·C.

## Lean

Planned modules:

* SignLogCapEngine2752: the capped engine words, block costs, and
  CodeAt facts on SignerLog.image.
* SignLogCapTree2752: the frame geometry (worker 8's LogHeap
  schedule) and the invariant.
* SignLogCapSteps2752: one lemma per cut point.
* SignLogCapSearch2752: the potential, the `Search` proof and `Seek`.
