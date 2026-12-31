# Share ChainRim slot proofs by radix

For the 38 Uniform2754ChainRimBinsU files on S keep each Slot
namespace, bucket and ready. Keep the original buildHistogram
evaluation with its original parameters. Make a Bucket from
the literal size and the three fields of the computed triple,
with no duplicate local definitions. Keep every mask and every
80-position decision boundary.

## Four shared lemmas

For b fixed at 0,1,7,8 respectively let m=255,255,1445,2025,
the corresponding radix. For all u,n, x : Fin 16 and p : Bucket
write f=fastRank u b n (maskFlags x) p.bins p.rows p.size.
The lemma finish for b takes one premise

    slice f a (min 80 (m−a)) = true

for each a=0,80,… below m, and finally

    spectrum p.bins m = p.freq.

It returns p.Good u b n x. Indeed sliceValid gives Valid on
each adjacent interval. By induction on the initial segment
of slices, Valid.next gives Valid from zero to the last right
endpoint, ending at m. Rewrite by fastRankEq. Valid.done now
supplies the first conjunct, and the spectrum premise is the
second. All endpoints are independent of u,n,x,p. In ready
apply this lemma and discharge the closed premises separately
by kernel decision. The mask is definitionally the original
testBit function. Keep the axiom reports for the four lemmas,
all ready statements and the existing final checked theorems.

## Price

Run `python3 -I -B docs/reduction/scripts/RimBucketShare2752.py`.
At 315d20a4c this verifies all 176 slots, 1536 contiguous
slices and 111280 position checks. Output SHA256
`aec22d6893772dec9ef9a01b397223185826a9fc3406d02a74601be0b98416b5`.

The 300908 B contain 275664 B of slot declarations, proofs
and reports. Exclude all options, namespace commands and file
headers. New per-slot text totals 28658 B. Allow 18000 B
for the four shared proofs, constructor and adjustments.
G9.4 neutral 0 μG, −229006 B or −60006 B after replacing
all 169000 B of SourceStructure row 18. No S1–11 overlap.
Estimate 0 s for the same decision count. Medium proof risk,
high heartbeat risk from up to 26 separate decisions within
a single theorem. Measure b=8 first. No claim of a checked
replacement.
