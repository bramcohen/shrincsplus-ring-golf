# One latest estimate suffices for both clients

On the TrioReuse implementation c666ba424 the latest cost in LatestWide
uses coefficient 496. FaceWide already proves the same conclusion with
coefficient 251196/512. Only the latter is needed. Retain the shared
digit and early proofs through the end of Window in LatestWide. Move
chargeThree into FaceWide, replacing its proof as follows in Window.Latest.

```lean
theorem chargeThree :
    amount 6 (fullEarlier lawTrim 6) + amount 7 (fullEarlier lawTrim 7) +
      amount 8 (fullEarlier lawTrim 8) ≤
    amount 6 (fourthEarlier 6) + amount 7 (fourthEarlier 7) +
      amount 8 (fourthEarlier 8) + 352614/10^9 := by
  have h : markFeeFace 6 + markFeeFace 7 + markFeeFace 8 ≤
      352614/10^9 := by decide +kernel
  linarith only [h, chargeRowFace 6 (by decide) (by decide),
    chargeRowFace 7 (by decide) (by decide), chargeRowFace 8 (by decide) (by decide)]
```

The existing individual upper numerators 106090768, 115840691 and
116180573 sum to 338112032 at scale 10^12, below 352614000. Summing
three inequalities and using h preserves the former ceiling. Both
Extensions.markAll and the new comparison use the unrounded function.
The 13 rounded fee statements are therefore unnecessary on the route.

TwinJoint imports FaceWide in place of LatestWide. ExtensionSplit and
ModelFinish still import LatestWide. The path from FaceWide through
ExtensionSplit and LatePairs to ModelFinish does not require TwinJoint.
Keep the 496 proof and rounded rows as an optional module if wanted
for other clients. Do not import them on either route.

In Window abbreviate the existing thirteen-way disjunction in q by
WideLoad q. Keep the same disjunct order. Use WideLoad (load i) at the
indexed calls. Unfold it before rcases or omega where needed, including
the call from Extensions.oneRow. As a further definitional shortening use
`if q < 10 then 1 else xs.getD (q-10) 1` for each of the six literal
tables with xs the ascending 13 entries at the original result type.
Below 10 and above 22 this gives the old default. Each interior lookup
is a closed reduction after splitting WideLoad. For positiveWide,
use the already available WideLoad hypothesis throughout digitsWide
and split the 13 cases before deciding both Boolean arguments. Preserve
the old unconditional statement instead if it has any other client.

LatestWide and FaceWide together have 33549 raw bytes after TrioReuse.
The span from namespace Window.Latest up to chargeThree is 7540, the
thirteen fee declarations 2540. Replacing 12 disjunctions saves another
1630 before declaring the abbreviation. Gross 11710, leaving 21839
before proof changes, queries and optional table compression. Their
combined allocation was 22203 before TrioReuse, so this is primarily
realizing the existing discount. Count only a measured residual and
never stack the earlier credit for the same changes. No μG or CPU credit.
