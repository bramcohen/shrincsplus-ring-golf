# Price of PairedLow splits on the 41-root inventory

W21.208, 2026-12-31 through 20:19 UTC. The adopted selection at d80a687bb5
uses the 20:15 snapshot. It keeps the four previous splits, adds twelve
and leaves 156 unchanged. The 20:19 snapshot shows the incremental cost
of one further failure. Neither selection has a packed RSS guarantee.

| source variant | inputs | minified B | packed helpers B | entries | headroom to 1000 | deployed subtotal B | delta vs four B | targets back in one helper |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| d567274d44 | 9211 | 406465873 | 405953365 | 957 | 43 | 405987316 | -42142 | 0/0 |
| fd13c5db29 four | 9323 | 406517846 | 405995437 | 959 | 41 | 406029458 | 0 | 3/4 |
| 428f9632b2 all 172 | 15011 | 409181420 | 408147064 | 1047 | -47 | 408184174 | +2154716 | 86/172 |
| measured 16 | 9683 | 406684539 | 406130643 | 964 | 36 | 406164839 | +135381 | 10/16 |
| 20:19 update, 17 | 9711 | 406697631 | 406141256 | 964 | 36 | 406175452 | +145994 | 10/17 |

The first 16 were measured by 20:15. A further int3m failure (return
code -6) on WidthRun15B6 adds 10613 B and zero entries after repacking.
The 17-target row is an unadopted alternative. Test WidthRun15B7Closed2752
directly to avoid the unsplit WidthRun15B6 dependency of the run aggregate.

The full increment over four falls from 2664146 raw bytes to 2663574
after minification. Packing adds 2072064 payload bytes, 6763 header bytes,
72800 fence bytes, 3080 option bytes and 9 root import bytes relative to
four. Relative to d567274d44 the full increment is 2196858 B and the
measured alternative is 177523 B for 16 or 188136 B for 17. Charge one alternative once in place
of the raw W21.205 and W21.206 estimates. The unreduced inventory itself
exceeds 33554432 B. These deltas precede forecast substitutions and any
declaration deletion requiring new ileans.

## Measured selection

Take the maximum logged peak in bytes across queue builds matching a
module trace in int3m, int3n or sheet1 manifests, including failed attempts.
Use strict >11811160064 B. The table drops Uniform2754PairedLow and
the width suffix Closed2752. Each width row lists peaks in block order.

| module | blocks | bytes |
|---|---|---|
| Q6Prefix | | 16781295616 |
| Q6S6 | | 16182886400 |
| WidthRun10 | 4,5,6 | 16793534464,15232794624,13242220544 |
| WidthRun11 | 5,6 | 16780771328,14536605696 |
| WidthRun12 | 5,6,7 | 16799956992,16196648960,13426950144 |
| WidthRun13 | 6,7 | 16787734528,13362429952 |
| WidthRun14 | 6,7 | 16800006144,13856849920 |
| WidthRun15 | 6,7 | 16792420352,14226276352 |
| WidthRun26 | 8 | 15511322624 |

WidthRun11B7 at 11794219008 B is close. Revisit with new peaks or a
higher forecast. Untimed inputs have the existing 10 GiB allowance.
Run28B2At64 from minctl1 lacks a matching route trace. WidthRun26B7 is
already split in the base. Two 11 GiB peaks leave 2 GiB for everything
else under 24 GiB. This arithmetic does not establish available reserve.

## Static accounting

Use Pack41's int3m/n union without the two probes, 9194 flat files and
17 dotted local dependencies. Overlay only changed src files by target
prefix from the two commits above, including each selected wrapper.
Apply syntax23 minify_text passes comments, docs, trail, blank and indent
with provider, vendor and lexer exclusions. Run the Pack41 static grouping
with sorted topological order, provider and external import profiles,
collision checks, first fit, 64 members and 5000000 B soft bound.
Remove member imports, regenerate distinct imports per helper and count
section fences and closures between members. Largest helper before option
is 4994192 B throughout. Entries include the directory, Solution.lean and
claim.json. Add 35 B per helper for the packaging option and actual
Solution imports (561 B, or 570 B for all). Common Solution body and
claim bytes are excluded.

Count a recombination when all row range or scalar Bound check modules
of a target map to one helper. Other targets span two helpers each.
The measured selection places the checks in only 11 helpers, up to 64
checks per helper. Individual queue peaks cannot certify those helpers.
Measure packed helpers before relying on parallelism. No Lean or packed
validation was performed for this comparison.

## Where the measured bytes go

For d80a687bb5 subtract the same minified lines from each base by
first token, counting line endings. The theorem category includes
any proof on its first line. Continuations go in the remainder.

| Added bytes | Over d567274d44 | Over fd13c5db29 |
|---|---:|---:|
| set_option | 50504 | 38520 |
| namespace and end | 48624 | 36880 |
| open | 5992 | 4480 |
| theorem | 38103 | 29238 |
| #print axioms | 11238 | 8592 |
| remainder | 15815 | 12155 |
| payload | 170276 | 129865 |
| original import lines | 48390 | 36828 |

Every one of the 472 new files repeats 107 bytes of options.
In order of maxRecDepth, maxHeartbeats and exponentiation.threshold,
428 use (66000, 250000000, 750000) and 44 use (55000, 155000000,
450000). Options and namespace boundaries alone account for 99128
of 170276 payload bytes. Import consolidation leaves those lines
intact. Sharing settings across unrelated members can change the
limits in effect. The measured cost retains all options, scopes
and axiom reports. No additional savings are credited.

## Follow-up evidence at 20:30 UTC

Five additional int3m measurements exceed 11 GiB. The first two
aborted and the remaining three completed above the planning cut.

| Target | Peak B |
|---|---:|
| WidthRun15B6 | 16792420352 |
| WidthRun16B6 | 16785899520 |
| WidthRun16B7 | 14930608128 |
| WidthRun17B7 | 16303865856 |
| WidthRun17B8 | 11920621568 |

Overlay these five from 428f9632b2 on the adopted sixteen, counting
15B6 only once. The same static procedure gives 9823 inputs,
406750029 minified bytes, 405929107 payload bytes, 105835 header bytes,
148803 fence bytes and 966 entries. With 561 root import bytes and
963 option lines the subtotal is 406218011 B. This alternative costs
53172 B and two entries beyond low16. The checks occupy 13 helpers
with 12 targets recombined into one helper each. W21.208 continues to
charge only the adopted sixteen. No source or queue change accompanies
this sensitivity calculation.

## Adopted five further aborts

The later decision selects 15B6 through 19B6 on top of the original
sixteen. This differs from the 20:30 sensitivity set in three targets.
The source revision bb78665fdc0fcddca2c673adf063da431b0c0f7e adds
140 modules and changes five wrappers. Its 9823 minified inputs cost
406749984 B before packing. Payload is 405929062 B, header 105835 B
and fences 148803 B. With 963 option lines, 561 root import bytes and
966 entries, the subtotal is 406217966 B, an increment of 53127 B
from the adopted sixteen and 230650 B from d567274d44.

This supersedes the former W21.208 charge. Fourteen of the 21 targets
recombine completely in one helper per target. The new selection
addresses source failures without establishing the packed peak.

## Withdrawal snapshot

At the withdrawal of int3m and int3n, seven additional successful
width checks exceeded 11 GiB. The table shows the maximum observed
trace-matched peak in bytes.

| Block | Runs in order | Peaks |
|---|---|---|
| B7 | 16,17,18,19,20,21 | 14930608128,16303865856,15019868160,15429271552,14851325952,16274243584 |
| B8 | 17 | 11920621568 |

For sensitivity only, select all 28 from the 428f9632b2 inventory.
The same static procedure gives 10019 inputs, 406841658 minified B,
406000373 payload B, 106297 header B and 151312 fence B. Including
561 B for root imports and 966 option lines gives 406292353 B and
969 entries. This adds 74387 B and three entries over low21.
Seventeen targets recombine fully into one helper per target.
Keep W21.208 at the adopted low21 charge.
