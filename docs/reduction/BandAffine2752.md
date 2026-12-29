# Direct hM1 balance for the 20-bit affine strict trial

At `d054f14037` use the existing
[hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean).
The proposed application in its namespace, with its opens, is

```lean
example (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ 1446026997566/10^9 + 123/1000)
    (joint : totalCost exactRows ≤ 2224525675/2^20)
    (late : lateSum ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_balance (F := 1446026997566/10^9) (J := 2224525675/2^20)
    (L := 1144) S hS retain joint late (by norm_num)
```

**Paper proof.** The 20-bit affine strict trial reports N = 2,224,525,675
ticks including spill. Given the corresponding inputs to
[joint_of_route](../../src/Uniform2752InteriorBandRoute.lean), divide
the conclusion by 2^20 to obtain joint. Use this exact
J = 2121.47300243377685546875 throughout. The rounded display
2121.473003 would be too large for the F in this application.

The maximum F at L = 1144 is 4711.5 − 1144 − J =
1446.02699756622314453125. Round F down to 1446.026997566.
Then 4711.5 − (F + J + L) = 457/2048000000000 > 0. This proves
the last argument above. Use the same sheet, scale proof and
remaining inputs as [security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean).
The fixed Fold caps also fit, with 14,708,373 ticks spare.

As in [BandRebalance](BandRebalance2752.md), the fee 0.123 sits
outside F. Subtract the terminal cap 103.713903664 for a direct
allowance of 1342.313093902, then the warm baseline 958.914184783
for **Δ ≤ 383.398909119**. Both alternatives of
[RetainDelta](RetainDelta2752.md) suffice under their stated inputs.
The direct installed price gives F ≤ 1176.213 with 269.813997566
to spare. Using the warm baseline and Δ ≤ 154.315223 instead
gives F ≤ 1216.943311447.

**Packed fallback.** The same lemma works with J = 2278702757/2^20
and F = 1394.359705924. If only J ≤ 2173.140295 is supplied, take
F = 1394.359705 instead, with Δ allowance 331.731616553. These
rounded caps sum with L to exactly 4711.5.

The [exact script](scripts/BandAffine2752.py) checks these balances.
The Lean application is a statement for integration. The physical
cost bounds and the repriced tick certificate remain inputs.
