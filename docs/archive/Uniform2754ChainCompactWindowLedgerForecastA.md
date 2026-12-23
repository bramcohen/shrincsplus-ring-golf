# Ordinary estimates after the exit adjustment, frozen projection A

All amounts are μG and smaller is better. This file only concerns ordinary schedules. The residual account and initial costs remain separate. All local filenames take the prefix Uniform2754ChainCompactWindowLedger.

## Interpretation

Start at Bill.csv. Its previous selected charge was 1521.687053. Corrections.csv updates every load independently except for the changed mixed exposure. That last step uses AnchorsA.csv and Forecast.py. Rebuild the frozen report with the following command from the trade2755 directory.

    L=Uniform2754ChainCompactWindowLedger
    python3 -B ${L}Forecast.py ${L}AnchorsA.csv /tmp/checkA.csv
    cmp /tmp/checkA.csv ${L}ForecastA.csv

The replay measures the extra cost over the mixed charge already in Bill.csv on loads 16, 20, 24 and 28. The first three were direct A−D+E runs. The last uses a degree cap of 16 and includes 0.005098 for the omitted contribution under the envelope described in Speed.md. Other loads use linear interpolation of (extra cost)/(earlier mixed charge) between those points and a zero fraction at q=2. The two nearer slope extremes give the lower and upper scenarios. Neither is a confidence interval or a mathematical bound.

| Scenario | Before new mixed exposure | At mixed projection |
|---|---:|---:|
| Gross | 2026.535148 | 2152.440057 |
| After prior, active and single | 1775.539939 | 1901.444848 |
| After secondary estimates | 1574.608106 | 1700.513015 |
| Also shorten single occurrences | 1564.809026 | 1690.713935 |

The mixed adjustment projects to 125.904909, with scenarios 100.490440 and 148.236695. ForecastA.csv records the central adjustment once. For another scenario, replace mixedForecast in the relevant total by mixedLow or mixedHigh. The signed secondary change relative to oldSelected is +178.825962 in the central scenario. It is not an independently additive correction to the new total.

## Components

* Later.py replaces the broad post-only interval by a separate interval for the earliest positive post slot t. A depth c≤8 marker can charge only u=t+c−10. Later markers have no smaller lower endpoint than t−10. The telescoping difference between menus starting at t and t+1 isolates this first slot without suppressing subsequent charges. Saving 13.119241 in every scenario.
* Saving.py applies the same shortened lower endpoint to the existing active and activesingle price reductions on their own support, without enlarging them to include the prior or the auxiliary near terms. Further saving 8.846684 after the primary credits.
* Stop.py retains exactly one positive slot t≤33, with all extra near terms and the special activation removed. Middle uses f≥2 and the componentwise minimum of all eligible base and activation prices. Post uses the reduced quote, after the active corrections. The exposure u ends at t−2. Discount the difference on this common positive portion only. This is optional in the last scenario, 6.525133 from middle and 3.273947 from post. It requires accounting for the positive portion on the omitted tail as well.
* The fixed first-two probe costs 4.536713 more in the secondary bill. The 850 input arrays match their zero-count filters and positivity tests. Interpolation.py adds 0.003508 for the degree remainder under positive moments. This does not certify floating-point roundoff. See Credits.md for the hypotheses needed to transfer secondary savings.
* Synthetic.py adds 15.346975 to cover the 1/128 branch's earlier possible exposure. See Speed.md. The constant term does not have a dependency on the normal first activation. Its physical necessity is still being checked.
* Donated.py handles the other near branch. Active f=1 subtracts 25/1024 from the full first fee, while the inactive branch still carries 25/1024 even with a later first or no middle term. Those contributions use different continuations. It is unsafe to assume cancellation at a single multiplier. Restore the full 25/1024 under the f=1 envelope, accounting also for the negative constant increment possible on q=4,5. Positive dormant contributions elsewhere are left in place. This adds 47.480491. The diagnostic secondaryShiftOnly instead adds just 9.201243, the difference of the two exposure windows. It does not address the different continuations. Do not use it in a conservative planning figure.
* The preceding envelopes cover the physical linear charge b+gN assuming the price templates hold. An exponential activation expansion is a convenient upper price. It cannot automatically be compared across templates as though the exponential surcharge were itself linear. In particular the common-support proof for secondary changes, the local row assumptions, the assignment-to-transfer correspondence and the positive expansion for the cut still have to be finished.

## Reproducing correction rows

Use the shared environment from Accounting.md, with the comparison inputs already present. Use a fresh directory for newly generated logs or filenames. Corrections.py expects the following files and the published FocusReport.csv and Interpolation.csv.

    for q in {4..28}; do
        python3 -B ${L}Synthetic.py "$q" 1.2 0 >> "$out/LedgerSynthetic-all.log"
        python3 -B ${L}Donated.py "$q" 1.2 0 >> "$out/LedgerDonated-all.log"
        python3 -B ${L}Later.py "$q" 32 1 >> "$out/LedgerLater-all.log"
        python3 -B ${L}Saving.py "$q" 3 >> "$out/LedgerSaving-all.log"
        for w in middle post; do
            python3 -B ${L}Stop.py "$q" "$w" >> "$out/LedgerStop-all.log"
        done
    done
    python3 -B ${L}Corrections.py "$out" "$out/corrections.csv"

The separate LedgerCoverage.py uses the raw mixed results. The later correction rows have their own filenames so the frozen projection remains reproducible.
