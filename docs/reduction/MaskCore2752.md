# Separate the concrete mask law from optional tops

Keep the initial namespace of Uniform2752FinalPTops2752 at cee444f0a
through the first `end Uniform2752.Reuse.Mask`. Preserve every definition
and its binders. The exact result is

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

For each supported table use first-pass bounds on all four component
families, then form nuBounds2752 by toNu. Apply law_installed to this
family. This proves the law over the joint average without moving any
loss or top hypothesis inside that average. Its only required imports
are proposed to be Uniform2752MaskAverage and Uniform2752MaskOwnerWitness.
Move the seven optional top results to an importer of the original mask
module and Uniform2752FinalPTopsAvg. Preserve their statements and proofs.
No tariff change.

The public MaskRecord and MaskFirstFacts need only the first namespace.
The signer snapshot adds a third direct client ReaderMeasureMask2752
using L2752 and W2752. Keep the original module name for the core, so
all three import it unchanged. The third is absent from the trial base.
Kernel validation of the signer overlay and its downstream clients
remains necessary. Preserve the optional module if an intended root
actually consumes one of the seven results.

Use `python3 -I -B docs/reduction/scripts/MaskCore2752.py DIR REPORT`
with RoleComparison inputs and its --files output. Freeze all 200
original outer roots of the 14,590-file induced graph before changing
one import. All 14,590 were reachable. Removing the optional import
disconnects 31 files worth 99,869 planned bytes (61,971 count, 37,898
reduction) plus the difference between 30,973 planned tree bytes and
the new core. The old Transport Kept route is among the 31. Reprice
context sharing after this cut. No double credit for earlier pruning
or any alternate graph. Four output lines have SHA256
`6c6ef66b5bf99a9eceb12439417f7bab757a6d4ace916d0e9872ae5eeabcee9f`.
