# Alternative use of Heavy slack. Raise F + J + L to 4829.9

At 5e5a8d2f5 the existing theorem witnessed_point2752_36cStoreUAV in
Uniform2752FinalPTopPoint36StoreUAV allows a and dd to vary. Use
a = 20169 and dd = 981. The sum remains 21150 and dd ≤ 1150.
Keep all of its other premises, including the diagonal bound. Work
in μG below and write ρ = 5713/4002. This uses the same slack as
HeavyPooledTicks2752, so the two spending plans are alternatives.

## Three required comparisons

1. Use DuoPrice2752 with the original deep cap. The unscaled heavy
   price H is at most (108586245 / 10^6) * 4002/4379 + 520025277 / 2^20.
   Thus ρ(H + 92 + 2 / 10^10) ≤ 981. This is the hh premise after
   multiplying by 10^6. The left bound is about 980.963657. Rounding
   the paired comparison to 109 before this step would be too loose.

2. Write M = 10^6 * ρ * tableCost repairRate. In the proof of
   m1_le_10375_balance in Uniform2752LocalFourHM1Fold reuse deep_le
   and paired_candidate with the same hypotheses on F, J, L. Change
   the last numerical comparison and apply lowCharge_eq directly.
   Assuming F + J + L ≤ 48299/10 gives

       M ≤ (5713/4379) * (2786815191/10^6)
             + ρ * (48299/10 + 123/1000 + 9199/1000)
         ≤ 10544.

   The intermediate upper bound is about 10543.943498. The current
   theorem fixing M at 10375 cannot be used as the adapter.

3. At the same tgt33 and scalar literals, the mean component before
   adding M is at most 28080. Establish this with the expression in
   Targets.meanSum at the new constant. Keep the original fee bound
   9625 inclusive of its additive term. Apply Columns.qMean_eq,
   Columns.qFee_eq and Columns.tableCost_add as in security_2752.
   The mean is bounded by 28080 + 10544 ≤ 40000. The fee is bounded
   by 9625 + 10544 = 20169. This proves hm and hr at the new split.
   Reuse the old colDiag, loss, top and reader facts unchanged.

Together these prove the same upper bound on actual as security_2752.
A replacement path must expose the new bounds through its intervening
wrappers. In particular the fixed hH1, hM1, meanSum constants do not
on their own imply all three new premises. No change to the certified
image, target security statement or total receipt ceiling is used.

## Pricing and limits

For example retain F = 1250 and tight J = 4271/2. Then L may reach
1444.4 instead of 1326. The extra 118.4 μG can instead be split
between F and L. No separate byte saving is credited here. Use the
larger allowance only if it eliminates a provider. Kernel work beyond
the existing proofs is a revised rational mean comparison on the same
84 cells and constant scalar arithmetic. No timing is claimed.

The exact fraction replay in scripts/ColumnBudgetSwap2752.py uses
the project load weights divided by the tick scale, dyadic literals
over 2^192 and width^(i+1), and 33 chosen triples. It obtains mean
28079.496726, fee 9624.191954 and diagonal 7034.283004 rounded for
display. This is numerical evidence for the revised mean comparison.
Individually reverting any chosen cell to its literal upper prices
fails the existing sufficient diagonal test at 7046.28. That test is
independent of a and dd. More fee room alone does not justify such a
removal. These comparisons do not establish lower bounds on the true
underlying prices.
