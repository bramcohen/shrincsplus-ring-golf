# One width proof for all active Walk loads

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WQ | paper and arithmetic, high | astra-w20 | WalkSmall2752.py and WalkUnion2752.py --tickets --small | 0 | −352918 supplier | 0 net credited, new checks unmeasured |
| WQB | conditional S removal after CW3 and WQ | astra-w20 | WalkUnion2752.py WQ | 0 | −10000 S | −474.52 gross plus one unknown |
| WQT | optional tighter subtotal only | astra-w20 | nine exact ceilings below | −1.382498951 Walk subtotal | 0 | 0 incremental |

## The substitution

At 275c88ebb SourceWalkGrid uses three separate paid inequalities
at t = 2,3,4. Yet joined_eq_sum holds from **2** through 18 and
RetainWidthSplit.glue requires only **3** ≤ t.val+1. So use exactly
the existing structural proof from source_joined on the wider
interval. All small thresholds are (1,1) by settingsAt. No change
to the deck, terminal price or direct side.

A guard-only edit is wrong. In RetainRefinedCaps2752, q=3 indexes
prices at 3−6 = 0 by natural subtraction. The three ticks sum to
232209, unequal to 350957700 as needed by glue. Instead give
widthTicks three explicit cases before the current lookup.

| q | width 16 | width 32 | width 64 | total | old ticks |
|---|---:|---:|---:|---:|---:|
| 3 | 5 | 1 | 1 | 7 | 350957700 |
| 4 | 724 | 40 | 1 | 765 | 54626071 |
| 5 | 18755 | 1081 | 9 | 19845 | 976935797 |

These are ceilings in units of 1/10^9. For WQ keep ticks unchanged.
Use the following statement in the scope of SourceWalkGrid.

```lean
theorem small_or_large_sum (q : Nat) (lo : 3 ≤ q) :
    widthTicks q 0 + widthTicks q 1 + widthTicks q 2 ≤
      RetainRefinedCaps2752.ticks q
```

For q ≥ 6 unfold ticks and simplify its guard. Otherwise split
into 3,4,5 and check the displayed inequalities. In glue set n to
the sum on the left and use reflexivity for total. Compose with
the cast of small_or_large_sum divided by positive 10^9. Thus

```lean
def WidthRows : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 → ∀ i : Fin 3,
  widthCost (sourceCuts t) t i ≤ (widthTicks (t.val+1) i : ℚ) / 10^9

theorem source_joined (rows : WidthRows) (t : Fin 28) (ht : 3 ≤ t.val+1) :
    joined t ≤ refinedCap t
```

In source_walk keep the zero case. In its complement compose
joinedBound with source_joined directly. Drop imports 4–6.
Pass the same widened domain through FixedUnit.receipts (both
premises), WalkNumerators, WalkChecks and all width row guards
through finalRow. Leave rank cutoffs, direct guards and older
unused alternative interfaces alone. The exact recurrence,
positive_unit, receipt, first_budget, content_score and
checkWidths_iff already operate pointwise. In certificate_iff
the second conjunct now splits on the widened domain in both
directions. Retain every existing check and add three triple
checks. Require a queue build including final soundness and
standard axiom reports. A Python match alone cannot close it.

## Replay and accounting

Run python3 -I -B docs/reduction/scripts/WalkSmall2752.py. It uses
the existing refined forward numerator, multiplies by weight
divided by 2^192 times the first deck (both factors in the
denominator), and compares exactly with the sum of the eight
separate backward prices before rounding. SHA256 over decimal
q, width and forward numerator separated by single spaces with
LF after each row in table order is
`3cb536dd02cf893bc7bfd48a0a20556b4a0b67c87ff97efc1ef9ef0408cbd4fd`.

WQT optionally lowers the small part from 1382519568 to 20617
ticks, giving 113464718028 total with the old large part. Change
ticks and reprove the totals in that variant. Do not also count
this as a saving at the weakened 1136.123 endpoint.

Use the WalkHeaders ledger with --tickets --small. After CW3,
OW, PX, WF and LT the additional cut has 180 modules, SHA256
`faec0f0784384c4fca0bc62ddf44123069b0ea9d8124a8cb8ed8a298a250ff58`.
38 in S (WarmProof Bulk family and Menu) are 54105 ledger B and
31 whole bundles. For the 37 tracked modules SourceStructure2752.classify
at 339386afd gives 31682 setup and 5276 scope bytes. Exclude
both completely to avoid overlap with packaging. Of 13548
remaining tracked B keep 3548 as reserve and claim nothing
for the 3599 B missing Bulk file. No credit for launches. The 142 outside S save 419637
tracked B plus 58281 from six excluded files. This assumes no
other root uses RetainWalkInputs2752 or the old paid lemmas.

Reprice the post-LT supplier sensitivity from scratch. 1960785
tracked plus 121718 excluded plus 10000 WF plus 25000 WQ reserve
less 140000 WS4, 35000 WH (49264 available), 50000 WD (60778),
25000 WN (44945) and 60000 WSpace (94851) gives 1807503 B.
That is 352918 B below WalkNames, 10871 B below the old 6.1
inventory. No WS5 credit. Measure three new triple evaluations
against displaced checks before claiming time. If needed spend
part of the reserve on three separate checked width witnesses
per load to keep peak memory down.
