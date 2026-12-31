# Price of the individual tag policies at load 22

Use [WalkTagTrials](WalkTagTrials2752.md) without either age
saturation or panel pooling and with the same cached input
as [WalkAgePrice](WalkAgePrice2752.md). The three width
ceilings before the rank and hot changes sum to 10651948268.
All columns here are billionths of one μG.

    python3 -I -B docs/reduction/scripts/WalkTagTrials2752.py "$tree/docs/reduction/scripts" 22 0,1 1,1 2,1 3,1 4,1 4,3 4,5

| policy | h | three widths | excess |
|---|---:|---:|---:|
| 0 | 1 | 10729474029 | 77525761 |
| 1 | 1 | 11981649765 | 1329701497 |
| 2 | 1 | 13721890968 | 3069942700 |
| 3 | 1 | 19018011802 | 8366063534 |
| 4 | 1 | 78089009921 | 67437061653 |
| 4 | 3 | 11584524952 | 932576684 |
| 4 | 5 | 10748665711 | 96717443 |

SHA-256 of the seven lines beginning with 22, including LF, is
`fedb08bcd5a5a89abb4b83d8e39d8da18034134661387f560652da677bfadfa2`.
The policy 4 at h=3 output, including its per-width digest,
agrees with the age-cap trial at 29,29,3. This is an
independent check of the inactive thresholds in that driver.

Policy 4 at h=5 increases the rank and hot upper by 21345641
at load 22. Using the same rule at h=3 costs a further
835859241 and decreases the dense six-output count by
8126892 per mode across all loads. For this comparison the
price is for one load and the counts are for 23. The h=1
version consumes over 67 μG at just this load. The h=3
and h=5 choices therefore remain the two options for the
combined age trial. A comparison to the installed per-width
bounds requires separate certificates.
