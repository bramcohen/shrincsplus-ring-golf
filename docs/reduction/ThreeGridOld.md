# Old B and C at the aligned cut

**Both lanes occur.** The rate 1/2048 for the fresh part of a single old release is sharp, even separately for B and C. This concerns the opening ledger for row 10, width 16, j=27, with [seven changes](ThreeGridChanges.md). It does not show that every continuation charged to these lanes is necessary. Run `python3 -I -B docs/reduction/scripts/three_grid_old.py`.

## Released helper

Use target owner zero and zero target bits. Encode an ordinary helper's owner and first 15 turns by 50201, so the owner is one and the site at 15 is 1025. The helper turns one, offering a singleton send at 15 and leaving difference two at 16. It had no earlier projected flags. The following two choices of twelve-bit word for each lane have no further projected flag, and a common site at the cut.

| Lane | Word on [16,28) | Site at 28 | First visit |
|---|---|---:|---:|
| B | 1989 or 4038 | 1985 (−64) | 32 |
| C | 0 or 2049 | 2045 (−4) | 36 |

Copy zero turns. In either case the first alias after the cut has site 1025 at the indicated date. Its next child is site one, a visit. No earlier word of the continuation uses that helper. With empty visit lists in idle words, the [backward rule](../../src/Uniform2754ChainRepairPhysicalPoolRule.lean) takes a fresh run at 32 back to B at 28. A terminal fresh visit in A at 36 gives B at 32 and C at 28. There is no need for a late mark. These are local path and lane witnesses. On the direct prefix take W empty, using another helper centered through 27 and losing the final comparison. The old helper offers neither child at the miss. The witnesses make no assertion about the probability of an entire signing key.

Conditional on the release prefix, either displayed site and its prescribed suffix has two preimages among 4096. This attains the ceiling. At age twelve the ordinary gone price per prefix is at least 1/1536 even on a discounted lane, so the fresh rate can be used. The same construction works for each earlier prefix with that fixed record and site. A later selected outer is a separate insertion in [Pairs](ThreeGridPairs.md).

## Unused different owner

Count all 15·2²⁸ prefixes for the same zero target, discarding direct flags, projected outer flags through date 26 and alignment at the cut. For each turn, test both actual and alternate child against the sibling. The two displayed sites have 1936723 and 1937622 preimages respectively, or 0.985068 and 0.985526 in units of 1/2048. The latter is the largest multiplicity at any site. Hence the quiet fresh peak has a representative usable by C. B has a representative within 0.05% of that peak.

Here are uniform upper bounds for unused labels. Write m=2049, c(n)=⌈n/m⌉ and

    Lᵥ = max(0, floor(16·2ᵛ/m) − c(2ᵛ)).

At a fixed terminal site start with c(16·2²⁸)−floor(2²⁸/m). Subtract, for v=7…15,

    Lᵥ · (floor(2^(28−v)/m) + 3·floor(2^(27−v)/m)).

The first term excludes the outer site at v. The three others exclude the two singleton turns and the turn entering alignment from the other alias. Entry forces a flag on the next step. The excluded sites are distinct at a fixed date. After one step from any of them the magnitude is at most four, and after eight it is at most 639. Thus no two of these exclusions can overlap. The site cap is **1952103/(15·2²⁸)**, or 0.992891 in units of 1/2048. This is for a quiet ending without selected insertions.

For an idle ending allow unselected outer flags. At each v=7…27 exclude the three turns above only on a first alias. From Lᵥ subtract the earlier-alias loss from [Pilot](ThreeGridPilot.md), truncating at zero. Multiply by 3/(30·2ᵛ) and subtract from one. This gives **1324368767/1342177280**. The two refinements require distinguishing unused owners and handling inserted appointments separately. Neither replaces the common old-pool charge in [Reserved](ThreeGridReserved.md).
