# Fresh tags and observations from one normalized decoder slot

Use the kernel, selector and tags in ReaderPosteriorKernel2752 at
819187013fa904b99f26ed054a5e93f018593824. The definitions below
implement Carbon3PosteriorKernelR13 sections 3 and 5.5 for any
specified carry reader. They use one decoder slot for the seed,
opening salt, dummy key, dummy message table and fiber table.

For a row e write `raw := e.2.1.1`, `h := e.2.2.1`,
`c := e.2.2.2.1` and `s := e.2.2.2.2`. Decode
`x := dk.dec raw h s`, and set `g := phiShift D book x.1 h`.
The liveness test is `posteriorGood hb input g = true`.
The observation head on the row is

```lean
(fun m => start (x.2.1 m),
 fun rm => posteriorDecoderAt hb input readCarry raw g (msgWords present h rm))
```

This is an observation of the original table's message coordinates.
The first coordinate is a start, taken from the decoded salt **word**
at the corresponding message.

## Constructing a live tag

The forward leaf type is
`Root.Leaf unitDraw (fun _ _ => Block.finish (D → Ans))`.
At the row use the leaf `z := ⟨(raw,x.2.2.1),(),g'⟩`, where
`g' := spliceMsg g x.2.2.2.1`. The forward leaf key is
`(raw,x.2.2.1,g')` by reduction of Root.key and Block.finish.
At this key:

* `LogRows.at_key` and `paidDecisions_spliceMsg` identify the
  failure with `LogRows.decisions hb C g`. Liveness follows from
  the row's Boolean test.
* Its mass is positive because the summand at z is strictly
  positive by `forwardLeaves_pos`, and all summands in the
  filter defining Leaves.mass are nonnegative.
* The key's decoder equals the decoder at g.
  `posteriorScan_spliceMsg` identifies the scan inputs and
  `paidDecisions_spliceMsg` identifies the failure inputs.
  Congruence of decoderP gives equality.

The first selector coordinate is `⟨c.1,hcoin⟩` in the positive
coin support. The ticket c has `c.2 : Fin (copies _ c.1)`, so
that natural multiplicity is positive. By `copies_cast`,
the coin weight times the nonnegative common scale is positive.
Hence the coin weight is positive.

The second selector coordinate is `⟨fib,hfib⟩` for
`x.2.2.2.2 = some fib`. Every decoded slot has positive kernel mass
at its actual value by `DecodedKernel.mass_pos_at_slot`. On a live
row, `posteriorProductWt_live_fiber` gives a `some` value with
strictly positive sfWeight for the decoder at g. The equality of
decoders gives hfib at the forward key.

The result is the sigma term consisting of the live leaf
`⟨z, hUsable, hMass⟩` and the two selector coordinates. Use it in
`tagRow_fresh` on `posteriorGood hb input g = true`, returning
`none` when the test is false. To avoid a choice of an unrelated
fiber, inspect the last coordinate of the actual decoded value.
The live `none` branch is impossible by the live fiber lemma.
Thus `tagRow_fresh e = none` exactly when the Boolean test is false.
