# Installed reader hit bounds and row-budget interface

R.13.6.1 uses the exact installed fields of
`ReaderInstalledLiveFees2752`. Work in
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees`
with the variables of that module.

```lean
theorem hit_dq_mid_up_j_bounds (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : {ω : Ω // B.usable ω}) (a s : Half) :
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i) ≤ installedD0 B GD ω.1 a s ∧
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i) ≤ installedM B ω.1 a s ∧
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.U ω) i) ≤ installedA B GD ω.1 a s ∧
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      installedJx B GD ω.1
```

`installed_hD0` and `installed_hA` are the usable projections of
the two installed hit indicators. `installed_hM` rewrites the gate
and serviced layer using the hypotheses and applies the middle-count
bound. `installed_hJ` uses the fact that First is the first branch
of the classifier. The four component theorems form the conjunction
in order. The adapter belongs beside the installed definitions.
`ReaderRowCharges2752` provides the more general, separate row
construction.

## R.13.6.2 statement

The target for the installed classifier, with the source equalities
`hΔ : GD.Δ = B.layer` and `hgate : GD.gate Tf = B.gate`, is

```lean
    (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedD0 B GD ω a s) ≤
      (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedH0 B GD ω a s) ∧
    (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedM B ω a s) ≤
      readerGamma * (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedZ B GD ω a s) ∧
    (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedA B GD ω a s) ≤
      (∑ ω : Ω, ∑ a : Half, ∑ s : Half, installedHu B GD ω a s) ∧
    ∀ (ω : Ω) (a s : Half),
      floorQ * installedJx B GD ω + installedH0 B GD ω a s +
        readerGamma' * installedZ B GD ω a s + installedHu B GD ω a s +
        floorQ * installedStar B ω a s ≤ installedFee B GD ω a s
```

The last conjunct is already `installed_budget B GD hΔ`. Its fee
is the classifier's installed row fee. Any use with the actual
external suffix bill additionally needs the installed-to-billed fee
comparison from the separate suffix billing premises.

The first three conjuncts are the exact `eD`, `eM`, `eA` inputs to
`ReaderInstalledSuffixBill2752`. That consumer currently obtains
them from explicit `famD`, `famM`, `famA` premises. The item 26
paper verdict at `96a43270a9` shows that under the census size bound
and source equalities the present classifier requires the corresponding
hit sets to be empty for those transfers. The application supplies
neither the required emptiness proof nor a replacement classifier
with separate pre-hit charges. Therefore the displayed mass transfer
and pointwise budget is a target statement. There is no unconditional
Lean declaration for it here.
