# What would replacing the paired replays buy?

At main 1c37db3f2 I found **no stage 3 paper proof of either
replay-free inequality**. The following is a paper proof of the
allocation and reach calculations only. None of the unused margin is
a proved price for a substitute.

## Size test first

On the 8695-module [S plan](SPorts2752.md), start from SecurityBands2752
and SecurityClose2752, traverse every internal import except the indicated
edges and sum each unreachable module once. The two families are disjoint
under this experiment. The union is checked separately.

| Imports removed | Lost modules | Raw source B | Remaining ranked gap if credited in full |
|---|---:|---:|---:|
| M1 to PairedLowComplete only | 0 | 0 | 27555974 |
| HeavyBillParts to packed schedule only | 0 | 0 | 27555974 |
| All 38 outside WidthRun edges | 281 | 1506756 | 26049218 |
| Both packed schedule edges | 321 | 331112 | 27224862 |
| Both families | 602 | 1837868 | 25718106 |

FinalPooled also needs PairedLow.verified. Five other low callers
in SPorts use individual replay witnesses. Remaining also consumes
scheduled109. Thus a scalar estimate alone cannot discharge the
unchanged interfaces. Remove obsolete consumers or prove their
stronger inputs. Check the refreshed declaration graph. The experiment
gives full credit even for dependencies the substitute may still need,
ignores new proof bytes and counts before minification and signer
overlap. It covers only these cuts. The old private 94 MB and 19 MB
estimates do not apply to the [remaining gap](SizeRoutes2752.md).

## Exact inequalities for an alternate proof

Use the namespaces of Uniform2752M1 and Uniform2752HeavyBillParts.
The zero-loss targets at the current charge interfaces are

```lean
Ledger2754.charge (smallBill pairedRate) ≤ (2786815191 : ℚ) / 10^6
10^6 * largeBill (during bothRate) ≤ (109 : ℚ) * 4002 / 4379
```

The first gives paired_candidate by charge_rescale. The second is
both_le. To keep the earlier high callers use scaleBill and the
positive scale 4379/4002 to recover the equivalent scheduled109.
The first inequality does not imply RaisedChecks by any interface
found. RaisedChecks asks for a ReplayBound for every q from 7 to 28,
including witnesses D, C and K. M1's screened packaging also uses
verified. A route using only a charge must change or prune it.

For a direct balance with changed consumers let s = 197/138 and
f = 197/151. Let B = F + J + L and T be the deep heavy tick ceiling.
The less restrictive Lean targets on the two respective routes are

```lean
Ledger2754.charge (smallBill pairedRate) ≤
  ((10375 : ℚ) - 197/138 * (B + 9322/1000)) / (197/151)
10^6 * largeBill (during bothRate) ≤ (71358 : ℚ)/100 - T/2^20
```

Here B and T are rational upper bounds. By deep_le the contribution
other than the paired low term is at most s · (B + 9.322), since the two omitted fees add to 0.123 + 9.199.
Multiply the first target by positive f, substitute charge_rescale,
add this deep bound and unfold lowCharge. The B terms cancel, leaving
10375. Conversely at equality in the deep allowance, any larger
permitted paired term would fail this arithmetic test. A sharper deep
proof could buy additional room. For high use coreSplit and mul_add,
add the deep ceiling T divided by 2^20 and cancel. This gives exactly
713.58 before applying the sheet scale. Equality in the deep premise
again shows sharpness for this implication.

## Price of relaxing the consumers

At the original endpoints the paired charges in candidate μG are
549002592627/151000000 and 21473/151. For low subtract the first from
10375 − s(B + 9.322). For high subtract the second from
s(713.58 − T/2^20). The table truncates positive margins downward.
Each row is a separate scenario.

| Premises preserved | Maximum increase in candidate μG |
|---|---:|
| Low generic m1_le_10375_balance, B = 4711.5 | 0.076791 |
| Low [Bands](LowBalance2752.md), B = 2280 + 2530580843/2^20 | 25.986637 |
| Low direct B = 1136 + 2135.5 + 1144, before other purchases | 422.627516 |
| High original hH1_of_rows, T = 520025277 | 168.491181 |
| High [split 287 and deletion 20](TradeRanks2752.md), T = 640359150 | 4.668088 |
| High [H221 speed package](GateVerdict2752.md), T = 643693341 | 0.128905 |

In particular the 3636 rounded comparison is too weak for the generic
low balance. Its excess over 3635.778759 exceeds 0.076792.
The original heavy row uses 114961936 final-date ticks, whereas
both later scenarios use 236771465. Do not combine the original
margin with the later prices. The latter require revised sum proofs.
Any purchase already made from one allowance reduces its margin.

## Evidence checked

On main PairedLowComplete.verified enumerates the replay family.
PairedLowSeven.payTarget and payDirect assume Beyond, an upper
bound for each width and each q from 7 to 28. PairedHigh.original
requires Endpoints. PairedHighPrice.direct assumes certification.
PairedHighIntegrated.exactThree and budgetThree require continuations
or slice checks. PairedHighBind.paired109 still assumes Remaining.
PairedHighDuoSchedule discharges the issue by table replay.
The paired sources on 72132845a, 0a0863c5f, 1905597ca, 7ddc9d7c6
and 315d20a4c likewise gave no unconditional analytic alternative.
The archived PairedHigh staging note and Shrink2752 regenerate data.
This search cannot rule out an unpublished replacement.

Run [PairedBudget2752.py](scripts/PairedBudget2752.py) with python3 -I -B
and the S directory containing graph.tsv and sizes.tsv. The script
checks the two digests and prints exact rational margins.
