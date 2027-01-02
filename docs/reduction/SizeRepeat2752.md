# Repeated statements and proofs in RT-01

RS-09a complements the [individual top 50 analysis](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560)
by measuring repetition across the whole retained pack. The measurements
use the 54,094,981 B RT-01 venue tree described in SizeShakeAudit2752.
Use the R4 source output and the packer from that note at the RT-01 pin.
The optional third path to the minification script writes the inverse
rename map and stops before computing the token totals.

```sh
python3 -IB docs/reduction/scripts/size_minification_2752.py \
  "$PACKER" "$OUTPUT/stage_r4/src" "$OUTPUT/names.json"
python3 -IB docs/reduction/scripts/size_repeat_2752.py \
  "$OUTPUT/venue" "$OUTPUT/names.json"
```

The screen uses the project's declaration parser on emitted Lean files.
For theorem and lemma blocks without double quotes, split at the first
assignment outside a bracketed expression after skipping assignments
for top-level let and have binders. Omit the name, assignment
and surrounding whitespace. For each side of at least 32 UTF-8 bytes,
replace decimal runs with a placeholder and group identical patterns
within each category. All byte counts use original packed fragments.
The exact-repeat column counts occurrences after the first for each
byte-identical fragment. The namespace column gives the most frequent
family after reversing R1 names and pooling indices. The example is
one original leaf in that family, with its pack suffix. Groups can
span multiple namespaces. The grouping key uses only kind and pattern.

**CONDITIONAL.** This is a lexical screen. The parser can misassign
commands, decimal runs can occur inside identifiers, and implicit
variables and local notation can differ between identical fragments.
The exact-repeat column measures duplicate text, with no credit for
removing it. A smaller proof must include any new shared lemmas and
their instantiations. A smaller statement needs a common indexed
form and all its callers. Neither can be assumed free.

## Measured results

The scan split 18,267,848 proof bytes and 8,715,338 statement bytes.
Repeated groups span 2,001,599 proof bytes in 2,566 patterns and
2,124,319 statement bytes in 2,085 patterns. The exact-repeat counts
are 1,097,375 and 1,019,192 B respectively. Even a hypothetical
removal of all exact repeats in this screen would leave 18,423,982 B
of the RT-01 deficit. The full route needs additional changes.

The three WarmCore stream signatures (lowAt, fineAt, billAt) have
155,718 B in exact repeats between them. Test an indexed checking
lemma with a common type before optimizing individual proofs.
The largest Late.Rows family has no exact repeats. Its 447 statements
differ in digits, so a cut needs a parametrized theorem. The paired
StepsR proof rows overlap neon-2's R6/R7 work at 621364ce0b.
Do not add these screen totals to any measured savings.

### Largest 50 repeated groups by packed bytes

| Rank | Kind | Total B | Exact repeats B | Uses | Leading namespace family | Pack and leaf |
|---:|---|---:|---:|---:|---|---|
| 1 | statement | 116,246 | 0 | 447 | `Short#.Primary.RootGame.Alias#.Reentry.Ordinary#.Triple.Repair.Lag.Physical.Late.Rows` | E501 `priceR32K0N10` |
| 2 | proof | 73,856 | 36,928 | 2 | `Uniform#.ChainDetailed.Product.StepsR` | E647 `grouped_sectors_le_scaledCst` |
| 3 | statement | 61,092 | 57,162 | 936 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `lowAt0Block3` |
| 4 | statement | 61,092 | 57,162 | 936 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `fineAt0Block3` |
| 5 | statement | 45,774 | 43,564 | 1,156 | `Uniform#.ChainDetailed.Product.Cell#_#` | E570 `cR_3_0` |
| 6 | statement | 44,244 | 41,394 | 936 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `billAt0Block3` |
| 7 | statement | 39,216 | 0 | 936 | `Uniform#.LateProduct.Fast.Bank.Run.Shared.N#` | E141 `d32_0` |
| 8 | proof | 25,920 | 24,762 | 447 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareR#K#N#` | E572 `bound10` |
| 9 | statement | 23,914 | 0 | 561 | `Uniform#.LateProduct.Fast.Bank.Run.Shared.N#` | E141 `x16range` |
| 10 | proof | 23,660 | 11,830 | 2 | `Uniform#.ChainDetailed.Product.StepsR` | E652 `prefix_tree_bound` |
| 11 | proof | 23,240 | 21,303 | 96 | `Short#.Primary.RootGame.Alias#.FastPairs` | E260 `t000` |
| 12 | statement | 21,500 | 21,070 | 600 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareR#K#N#` | E572 `ck21` |
| 13 | proof | 20,343 | 0 | 312 | `Alias#.PairLite.Tape.P#Kernel` | E387 `s2k0f0` |
| 14 | statement | 16,980 | 16,222 | 447 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareR#K#N#` | E572 `bound10` |
| 15 | proof | 16,420 | 0 | 435 | `WarmCore.Slice#B#Q#` | E065 `p0` |
| 16 | proof | 16,420 | 0 | 435 | `WarmCore.Slice#B#Q#` | E064 `p0` |
| 17 | proof | 15,904 | 15,336 | 28 | `Alias#.PairLite.Tape.P#Kernel.Tile.Q#B#` | E415 `complete` |
| 18 | proof | 15,750 | 15,435 | 450 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted.Fast.ShareR#K#N#` | E572 `h8` |
| 19 | statement | 15,632 | 0 | 279 | `Uniform#.ChainDetailed.Product.Cell#_#` | E579 `cMeta_ok_10` |
| 20 | proof | 14,080 | 13,970 | 128 | `Short#.Primary.RootGame.Alias#.Reentry.Ordinary#.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU#B#N#.Slot#` | E487 `catalog` |
| 21 | proof | 13,600 | 13,175 | 32 | `Short#.Primary.RootGame.Alias#.Reentry.Ordinary#.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU#B#N#.Slot#` | E497 `catalog` |
| 22 | statement | 13,474 | 0 | 264 | `Alias#.Integer.Alias#Check#` | E144 `size1u16` |
| 23 | statement | 12,564 | 0 | 246 | `Uniform#.ChainDetailed.Product.Cell#_#` | E579 `wf_ok_10` |
| 24 | statement | 12,515 | 0 | 145 | `Uniform#.LateProduct.Fast.Bank` | E117 `sum4_0_false` |
| 25 | statement | 12,024 | 0 | 144 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 26 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E181 `check5L6` |
| 27 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E181 `check4L6` |
| 28 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E173 `check3L6` |
| 29 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E173 `check2L6` |
| 30 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `check1L6` |
| 31 | statement | 11,694 | 10,964 | 321 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `check0L6` |
| 32 | proof | 11,571 | 11,172 | 87 | `Uniform#.LateProduct.Fast.Bank` | E127 `sum1_0_true` |
| 33 | statement | 11,348 | 0 | 136 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 34 | statement | 11,124 | 9,888 | 162 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `lowAt0Block0` |
| 35 | statement | 11,124 | 9,888 | 162 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `fineAt0Block0` |
| 36 | statement | 10,672 | 0 | 128 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 37 | statement | 10,672 | 0 | 128 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 38 | statement | 10,320 | 440 | 258 | `Short#.Primary.RootGame.Alias#.Reentry.LargePort.S#b.Load#` | E616 `words206` |
| 39 | statement | 10,230 | 9,920 | 264 | `Uniform#.ChainDetailed.Product.Cell#_#` | E640 `cR_2_0` |
| 40 | statement | 10,230 | 9,920 | 264 | `Uniform#.ChainDetailed.Product.Cell#_#` | E640 `cR_1_0` |
| 41 | statement | 10,230 | 9,920 | 264 | `Uniform#.ChainDetailed.Product.Cell#_#` | E640 `cR_0_0` |
| 42 | statement | 9,997 | 0 | 120 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 43 | statement | 9,997 | 0 | 120 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 44 | proof | 9,894 | 9,603 | 34 | `Uniform#InteriorBandSieveBinsData#` | E029 `rows_good` |
| 45 | statement | 9,558 | 0 | 66 | `Alias#.Integer.Alias#Check#.W#` | E144 `result` |
| 46 | statement | 9,396 | 9,048 | 162 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `lowAt0` |
| 47 | statement | 9,396 | 9,048 | 162 | `WarmCore.Intake.Light.Stream.Stream#Q#` | E162 `fineAt0` |
| 48 | statement | 9,322 | 0 | 112 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E143 `r0h0` |
| 49 | statement | 9,322 | 0 | 112 | `Short#.Primary.RootGame.Alias#.Reentry.Uniform#.HighSource.Rolling.RimArithmetic.Fusion.Direct.B#` | E133 `r0h0` |
| 50 | proof | 9,264 | 8,685 | 16 | `Short#.Primary.RootGame.Alias#.Reentry.Ordinary#.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.HistU#B#N#.Slot#` | E497 `catalog` |
