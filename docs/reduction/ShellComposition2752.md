# Compose the issued reader within 24000 new bytes

Section 2 estimates 64200 bytes. Use the reached route of
[ShellNonce](ShellNonce2752.md) and the physical comparisons of
ReaderPhysicalAcross2752 and ReaderPhysicalRows2752 at bb74e07c2.
In the A5 namespace with Payment open, the one directional lemma to
implement is

```lean
theorem offerIntoCut {x X : Paid} {D W U : MachineState}
    (r : Launch X D W) (C : RingCut X D W U)
    (key : X.sk = x.sk) (place : X.p = x.p)
    (carry : (result X .ht0).2.2 = (result x .ht0).2.2)
    (answers : ∀ q, permitted (.leaf x.p) q → X.h q = x.h q) :
    HasOffer x → HasOffer X
```

A successful witness on the left contains its own launch and cut.
Extract them as in ReturnedOffer.visitSuccess. Retain the original
pre and post segments. On this left cut and the supplied right cut
use the first seeks with their row certificates. At the common place
localLabels uses only permitted answers and the common key. Transport
row two through beforeOwner on both sides and use the mixed physical
left and model right labels. The carry gives the common input to the
owner. For high words compare through the initial image after removing
only the disjoint input writes. Apply the mixed progress comparison
starting with the left success. An earlier retry contradicts that
endpoint. Extract the right success from the paired owner result.
This still requires the actual row-copy and mixed progress proofs.
No proof of a right offer may be used to construct its initial pair.

Recover offerAcrossCut by applying this twice. The reverse call takes
the supplied left launch and cut, the three symmetric equalities and
the answer equality reversed after transporting permission along
place. No uniqueness of cuts, launches or first seeks is used. In
the lookup application, ringAcross separately supplies the other
cut and carry. Use firstHash_off only on the permitted query class.
This proof compares equal keys. Section 9 covers the distinct-key
upper comparison under its own hypotheses.

| Rows | Original B | Ceiling B | Delivery |
|---|---:|---:|---|
| 2 and 2.2 | 840 | 2000 | Apply the direct CacheEvidence on the fixed member |
| 2.1 | 25920 | 5000 | Use trial-relative control on the observed witness |
| 2.4 | 16992 | 0 | Alternate two-shot route only |
| 2.5 | 20448 | 17000 | One mixed comparison and symmetry |
| Total | 64200 | 24000 | |

The 20160-byte alternate OnSupport construction in 2.1.6 is excluded
only while using the direct proof. Retain Fixed and Scheduled wherever
the chosen witness needs them. No universal plan on arbitrary arrays
and no inference from mere existence to agreement of chosen outputs.
If the direct proof fails, restore the cost of a replacement and
recheck the selector before using a different route.
