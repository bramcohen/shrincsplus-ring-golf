# Reconstructing the short paths and their columns

For W17.SSC (ShortStreams2752 at b7f805bdb) use main
ba77e73e238c6e12f276bce4e08786de37de61dc with this script.
Run `python3 -I -B docs/reduction/scripts/FrontPathCheck2752.py`.
Only the literal arcs and piece boundaries enter the reconstruction.
The short paths, column lists and profile book are comparison inputs.

## Ordered path check

Enumerate prefixes of length at most five in preorder with children
in increasing index order. Last and penultimate indices start absent.
Require increasing left and right endpoints, next left strictly
above the penultimate right if present and at most one arc of age
zero. With absent endpoints encoded by −1, the two left comparisons
are exactly max(loOf1A,prior1) < loA+1 after adding one to both
sides. The initial right bound is zero. Add max(0,left−lastRight)
to the accumulated gap. A value above 36 rules out every extension
and all later siblings, since the left endpoints are sorted. Test
the final suffix 128−right when emitting a prefix only. Descendants
may shrink that suffix. By induction on remaining depth this gives
the ordered chunkA output, with a prefix preceding all its children.

Group by first index. All 24 sl lists agree exactly and indices
24 through 68 have no output. The 44 piece boundaries partition
these lists without overlap or omission. The largest is sl5 at
10987 paths, pieces 14 through 20 of length 1500 and 21 of length 487.

## Profile check and regression cases

Form the uncovered half-open intervals including the suffix.
For each scale 16,32,64,128,256 multiply both ends and take the
union modulo 2049. Any interval of length at least 2049 covers all
residues. Otherwise reduce its start and split once at wraparound.
In sorted order an interval [l,u) adds max(0,u−max(l,right)) points,
where right is the largest previous end. If l<right, an earlier
interval reaching right starts at or before l. This proves the
increment and computes the same cardinality as the union of block
masks, independently of the bit-count implementation.

Use path length, gap sum, missing endpoint count and these five
cardinalities for profileA. Place each pair in column seven times
the minimum age capped at two plus lastAge1A. All 42806 pairs in
the 44 ordered lists of 21 columns agree with SetsData. SHA256 of
the concatenated Python repr of each reconstructed piece followed
by LF, in piece order, is
e4f95e56b87b6df89e1a76eac261d6d705042704b42bbed86364cf934a7ec646.

Exactly three occurrences fall outside the 3100 distinct profC
literals. All have profile (3,0,0,[0,0,0,0,0]).

| Piece | Column | Arc indices |
|---|---:|---|
| 11 | 1 | 4,21,37 |
| 12 | 9 | 4,21,53 |
| 14 | 2 | 5,21,53 |

If testing c5, include il14. It exercises a full piece and the
extra profile at index 3100. Without the extra value the original
profOf default has length zero, contradicting length three on this
path. Keep all three cases for regression. This is a Python check,
with no additional credit or claim of Lean validation.
