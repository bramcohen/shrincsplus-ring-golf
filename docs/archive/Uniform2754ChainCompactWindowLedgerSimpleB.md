# Minimal ordinary route, projection B

ForecastA is frozen. This separate scenario uses six mixed measurements and four explicit recoveries of the first-slot constant. Smaller costs are better. Positive ordinary increases consume the general margin. This is a numerical forecast, not a certificate.

| Scope | Mixed modeled addition (μG) |
|---|---:|
| q4–15 | 5.384851 |
| q16–19 | 22.622548 |
| q20–22 | 29.941140 |
| q23–28 | 65.471334 |
| Total | 123.419873 |

The two new measurements at q23 and q26 were 0.331814 and 0.876047 below A. Including them lowers the central mixed forecast by 2.485037. The range across neighboring-ratio scenarios shrinks from 47.746255 to 26.233504. These spreads measure sensitivity only. The old q4–15 range was anchored at zero for q2, and only measurement can test that assumption.

## Proof scope

Use the positive exposure comparison from Mixed.md. Keep the shifted and spaced A, D and E prefix distinctions. At a first regular middle slot j+f, apply the broad excess from j+f−10 onward. For no paid middle test and a nonempty post branch use the broad interval j onward. Keep the separately priced direct branch with its cap-two prior calculation. Together these dispense with the earliest post partition, the single-occurrence stop rule, both active reductions, the prior-only grant reduction, all secondary credits and the 17-node interpolation.

The charge with both full fallback reserves is 2163.074261 against 1521.687053 previously selected. A hypothetical 665.000000 gain elsewhere leaves 23.612791 for other changes, or 12.783366 at the high mixed scenario. Apply such a gain at most once in the system budget. An analyst working from an existing forecast that already includes it should simply replace the ordinary charge.

The four explicit 25/1024 restorations through q16,20,24,28 save 8.796118, giving 2154.278143. Keeping the nominal synthetic charge and removing its separate excess reserve gives 2138.931168, or 2149.760593 in the high scenario. See Restore.md for the geometric condition. All other loads still pay the full dormant allowance in this report.

Two further simplifications are expensive. Paying the broad post uplift even in the all-direct branch costs 58.078573 before adjusting its prior factors. Using the gross prefix in all no-middle branches would raise the no-middle bill from 1423.790814 to 1525.370884. Discarding the spaced comparison costs 3.075210, 8.004541, 8.123989 and 7.678330 at q16,20,24,26 alone. Retain those original positive comparisons until the total remaining budget warrants changing them.

## Reproduce

    L=Uniform2754ChainCompactWindowLedger
    python3 -B ${L}Simple.py ${L}AnchorsB.csv ${L}FeesB.csv /tmp/checkB.csv
    cmp /tmp/checkB.csv ${L}SimpleB.csv

The measured and checkedRestore flags refer to numerical runs. The raw charges remain conditional on the physical rows and exact arithmetic. No bill in this table includes the residual component.
