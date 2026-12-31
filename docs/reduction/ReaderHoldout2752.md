# Reader sample overlap and stability of the paper rate

W21.95 is a sensitivity relative to FullScope2752 at
077168a8b. The 24 W21.92 samples were chosen separately.
All 24 Git blobs also belong to the 188 observations
used for class R. Do not add them as new independent
observations. For these blobs all adjusted times match
the model, 22.72 CPU seconds total. Each source has a
completed trace matching its queue build manifest.

Run python3 -I -B docs/reduction/scripts/ReaderHoldout2752.py
with the frozen FullScope refs file and optionally the
queue builds directory for the hash and trace checks.
Select precisely the 1107 stage 4 rows in sections 1, 4
and 5. Refit class R on the full sample, the complement
and the small sample alone. The full fit checks every
existing byte and CPU tag of these rows. Class P and
all written file prices remain unchanged.

## Fitted rates

For a module with d declaration headers use trimmed B/d
and clipped CPU/d. Take the separate linear interpolated
quantiles at 50, 75 and 90 percent, adding 9.4/(16m)
CPU seconds per declaration for median header count m.
Round rates to whole bytes and milliseconds, then halve
and round again on joins. Estimate peak at percentile 95.
The 24 have 234 declaration headers including 123 theorems.
Their FullScope lexical proxy has 82376 bytes, compared
with 85197 using the W21.92 layout passes. The lexical
proxy is used throughout this test.

| Fit | Headers | m | S/M/L bytes | S/M/L CPU s | Peak GiB | Total B | Total CPU s |
|---|---:|---:|---|---|---:|---:|---:|
| All 188 | 1336 | 6 | 504/781/1217 | .225/.373/.641 | 6.54 | 591234 | 276.326 |
| Other 164 | 1102 | 5 | 524/795/1332 | .246/.400/.686 | 6.53 | 612813 | 298.921 |
| Selected 24 | 234 | 6 | 383/508/710 | .192/.318/.509 | 6.55 | 412476 | 233.853 |

Leaving out the 24 adds 21579 B and 22.595 CPU seconds
at zero μG. Holding the launch divisor m fixed at 6 in
the complement gives 280.974 seconds. Thus 17.947 of the
22.595 seconds comes from the median header count change,
including rounding interactions. A continuous estimate of
launch count from the actual grouping plan would remove
this particular discontinuity.

Retain the full reference set. This row describes a change
of fit only. Applying it on top of a fresh calibration
would double count. The sample mix and differing declaration
counts explain why directly substituting the small sample
would be a weak basis for a lower estimate.
