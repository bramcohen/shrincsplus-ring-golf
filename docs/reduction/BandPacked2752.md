# The packed interior input to hM1 at 2,752

Paper statement at `542a0b5a8f`. The rounded caps F = 1394.359705924,
J = 2173.140295 and L = 1144 suffice for hM1. Their sum is
4711.500000924. This exceeds the sufficient threshold of
[hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean) by
924/10^9. The low charge itself has enough room.

## Statement for the rounded caps

Use the namespace and opens of Uniform2752LocalFourHM1Fold.
Here is the proposed declaration with its paper proof below.

```lean
theorem hM1_of_packed {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (hF : F ≤ 1394359705924/10^9) (hJ : J ≤ 2173140295/10^6) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375
```

**Proof.** Adding the caps with the two fixed charges gives

    F + 123/1000 + J + L + 9199/1000 ≤ 4720822000924/10^9 = ℓ.

Rewrite joint by [interiorSum_eq](../../src/Uniform2752LocalFourHM1Joint.lean).
Apply [deep_le](../../src/Uniform2752LocalFourM1.lean) at lo = ℓ
with retain, the rewritten joint, late and the displayed inequality.
Add [paired_candidate](../../src/Uniform2752M1.lean) at the same
sheet and scale. By the definition of lowCharge,

    lowCharge S ≤ (5713/4379)·(2786815191/10^6) + (5713/4002)·ℓ
                = 54048162461003057/5209500000000
                = 10375 − 400038996943/5209500000000 < 10375.

Apply [hM1_of_lowCharge](../../src/Uniform2752LocalFourHM1.lean).
This proves the declaration. In the final application follow
[security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean)
with the two revised cap hypotheses and hM1_of_packed in place of
hM1_of_fold. The other arguments are unchanged.

## Using hM1_of_balance directly

If the supplier has the [packed tick bound](BandRebalance2752.md)
including spill, pass J = 2278702757/2^20 directly. At the same
F and L caps the balance has slack 2023/2048000000000. Indeed
2173.140295·2^20 = 2278702757.96992, so an **integer** tick
certificate below that ceiling also suffices. A rational bound on
totalCost alone gives no such integrality.

If only the rounded J bound is available, lowering the F cap to
1394359705/10^6 makes the sum exactly 47115/10 and suffices for
hM1_of_balance. This second option allows Δ ≤ 331.731616553 by
[RetainRoute](RetainRoute2752.md). The rounded-cap declaration above
keeps the full Δ allowance 331.731617477.

The [arithmetic check](scripts/BandPacked2752.py) is conditional on
the three charge bounds. No trial total is assumed certified.
