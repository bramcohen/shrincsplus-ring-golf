# The deterministic HT2 offer trace fits its installed allowance

The remaining `Fits .ht2` test in `SignLogHeapRootSupply2752` is true for
the installed constants. The HT2 credit is 1,328,199 and the ordinary
search allowance is 664,545,366. Subtracting 198 times the credit and
the reserve of `14 * 65536` gives `work .ht2 = 400,644,460`, equivalently
the result from the direct `work` formula. There are 1,024 frames and
`rootSetup .ht2 = 403 + 74 * 1023 = 76,105`. The left side of `Fits .ht2` is

```
316740364 + 62 * (1328199 + 1) + 12 * 320 + 2627 + 40 + 76105
= 399171376.
```

The slack is 1,473,084 cycles. This is a closed numerical decision, just
as for `fits_ht0` and `fits_ht1`.

The existing exact builder, search-list permissions, and offer callback
permissions apply to all three layers. Use `Fits .ht2` to instantiate the
same deterministic result for HT2 and obtain its exact timed, scan-free
body, report frame, and successful handoff. A successful HT2 leads to the
HT1 builder, which provides the thirteen-instruction scan-free pad just as
the HT0 builder does after HT1. The existing last-level miss proof uses
`lower_back` and holds for the HT2 miss branch as well. Consequently a
physical HT2 request also has a following or rejection candidate through
which an unfinished Ready is impossible.
