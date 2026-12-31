# Incremental signer CPU sensitivity

The 117-group estimate in OwnerBundles2752 covers launches only.
At the same fixed cost a partial sample adds **2552.07 CPU s** to
those launches for work beyond startup, before charging the other
1486 modules. Do not subtract any of this from the S time scenario.
No timing change is established for the revised proofs.

Run SignerTiming2752.py on the four-field manifest, window117.tsv
and the shared builds directory. Select completed capsplit2, capsplit3,
a5lower2 and a5follow2. Use local logs with exactly one timed process
record and maximum RSS, no error or sorryAx, an olean and byte-identical
Lean source. Retain the cheapest user plus system sample for each
module. Mixed imports, tool states, caches and machine pressure
remain uncontrolled. The --paths output includes sample rows with
module, group, CPU, user, system, real, RSS and job. The digest is
00ea952d5c5b592a4c4ad88c74cffeb1d36844611ea99b6dac37d350ddfaf381.

The viable sample covers 533 of 2019 post-bypass modules, 2905369
of 11339031 raw B before replacing imports. Of the 117 groups,
70 have samples and only three have samples for every member.
The selected records come from capsplit2 (6), a5lower2 (446)
and a5follow2 (81). Together they ran 2538.48 user and 3058.63
system seconds, 5597.11 CPU s. Their sum of real times, 22088.03 s,
includes contention. It cannot serve as elapsed time on two workers.
The largest eligible single-process RSS is 7747715072 B for
SignLogPathPrefix2752. Peak group memory remains untested.

For observed CPU cost c and assumed removable startup h per input
module, assign max(0,c−h) to the proof. Charge the proposed output
group launches separately at 117 × 5.76 = 673.92 CPU s. Varying h
tests how strongly the estimate depends on the startup assumption.

| h | Additional sampled CPU s | Including launches |
|---:|---:|---:|
| 2.88 | 4062.07 | 4735.99 |
| 5.76 | 2552.07 | 3225.99 |
| 8.64 | 1161.68 | 1835.60 |

This is neither a lower bound nor an extrapolation. It assumes no
slowdown or speedup within a group, no change to import costs beyond
the assumed startup and no extra cost for the 33 edited clients.
Both undercounting missing proofs and overcounting reused work are
possible. Suggested pilots by individual user time are
OwnerMatchedExit2752 (60.41), SignOfferUpperCode (52.80),
SignOfferZeroCode (45.35), SignUpperSplitCalls (42.77),
SignLogRun2752 (41.30) and SignLogHeapRange2752 (31.43).
Do not credit any pilot twice against this sample.

## Offer return pin adjustment

The manifest still has the unqualified versions of SignLogOfferDecision2752,
SignLogOfferEnd2752 and SignLogOfferBody2752. Integration commit
61835d698f6599051cb16875d460066becdf947e ports the three-file
4e3b045b3 fix with four axiom diagnostics. Relative to the original
blobs this adds 114, 47 and 44 B, respectively, at unchanged imports
and statements. Include 205 B once when updating this pin, subject
to a fresh source inventory and the next shared build.
