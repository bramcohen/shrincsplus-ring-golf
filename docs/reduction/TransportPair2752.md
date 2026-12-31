# Joint price for the two transport suppliers and sparse bins

The 182,909 B inventory charge for TransportCheckG is superseded.
FullRoute stage 5 takes the two files together at c1bcd2d81, charging
16,070 for N and 49,216 for G. Therefore a6b3b93a8 at 16,827 B for G
alone saves 32,389 B if N stays on the dictionary and the decoder is
already available. The literal decrease of 233,904 B is not additive.

## N supplier

Apply the rectangular induction of NextFive2752 to JN and WN0 through
WN8 at 027fe2d842. JN is 48 by 32 with maximum 1023 so two little-endian
bytes suffice. The first eight WN tables are 64 by 16 and the last is
one by 16. Their maximum is 47. The recovered cell at row r and column
c comes from the k bytes starting at k(rw+c), where w is the column
count and k the byte width. In particular the singleton WN8 covers the
last offset 1536. Keep the ragged LN literal unchanged. This preserves
the lags used by both N and G.

In Uniform2752InteriorBandTransportCheck use the same private reshape
and matrix signatures as in NextFive2752 and preserve the interfaces

```lean
def JN : List (List Nat)
def FN : Fast
def WN0 : List (List Nat)
theorem cN0 : chunkOk FN.joint false 1024 WN0 = true
theorem cN8 : chunkOk FN.joint false 1536 WN8 = true
theorem certN : Certified FN false
```

For j from zero through eight use offset 1024 + 64j. Keep the nine
kernel checks, six lag checks, certN and both value proofs unchanged.
As for G the checked results have no hypothesis about the generator.

## Combined accounting before changing N

FrontStatus substitutes five data families, selection, menus, Agg,
MainR and ExtraR. None is BinsData. Its 34 entries retain 270,961 B
from ResidualMix. At f6aa1ae71 the 34 files cost 124,166 B and their
reader costs 1,908. The frozen inventory has only BinsLookup as a direct
client, then RetainedFrontGaps. Retain both and RetainedFrontWalk.
Its shape checks need unique keys and columns as well as bounds, so
the identity of the recovered ordered tables matters beyond goodE.

Charge the 2,197 B codec once. Against SheetCosts2752 the combined
conditional improvement is 270,961 − 126,074 + 49,216 − 16,827 − 2,197
= 175,079 B. This leaves 1,628,458 B over before changing N or cache.
The substitutions use full source bytes as in FrontStatus and stage 5.
No paired supplier transfer factor applies. The effective price of
G remains conditional on retaining an importing client. At 027fe2d842
RatesCheck imports it, whereas the frozen inventory goes through
RetainedTransportCheck. Include only one replacement in the final graph.
