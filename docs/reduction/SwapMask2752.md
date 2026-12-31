# Separate the optional comparisons from the int3 mask law

Use the consumer boundary of e28834a6e with the proofs at d567274d44.
The two direct callers MaskRecord and MaskFirstFacts agree byte for
byte across these revisions. The only top-level theorem they receive
from the concrete mask namespace has statement

```lean
theorem law2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))
    (fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)) :
    Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Laws
      (avgKeys nu (Short2755.Primary.RootGame.Alias29.External.Experiment.original D))
      (productFail (L2752 D) (W2752 Ut Us Ub Uo))
```

Build nuBounds2752 from the given first-pass witnesses on the support
of nu by toNu, then apply law_installed to that bound at L2752 and
W2752. The proof uses MaskAverage and MaskOwnerWitness only. All seven
other comparisons occur after this namespace ends. No other tracked
Lean source at the integration base refers to those seven names.
Move their complete original namespace into FinalPOptionalTops with
imports FinalPTopsAvg and FinalPTops2752. Retain the three qualified
ScalarStore names from int3 inside the optional source. This lets
users of the seven comparisons import them explicitly.

The two Mask callers still receive the same law. Changing their
dependency removes only Uniform2752FinalPTopsAvg from the static
41-root walk, saving its 31436 bytes in addition to 42775 in the
concrete mask file. The optional file remains available outside that
walk. Check it separately as well. These are source-closure changes,
with no further deduction from the replacement forecast.

## Isolated S04 on int3

Use d567274d446ca8cf5e1454e2cc4c305627e170eb as parent.
Apply the argument above only to the Uniform2752FinalPTops2752 group.
The reference change is 4765749ac. Keep unrelated suppliers at
the parent revision. Probe the 7 roots of the 41-root
inventory whose original imports reach the replaced files.
Count each helper once in the union. No timing credit is assumed.
