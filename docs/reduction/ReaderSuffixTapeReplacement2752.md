# R.12.2 replacement of the current suffix word

The two tape experiments in [ReaderTwoWords2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/55892c9f9adf0f869451bb153144282f3ba425d3/docs/reduction/ReaderTwoWords2752.md)
can reuse existing run lemmas. This establishes the ordinary
pre-answer state equality on the full installed grid.

## Prefix equality for a fixed schema

In `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed`, take
`S : Schema sz K`, `t : Raw sz Bool`, and `x : K × Coord → Label`.
The following statement uses the existing `Run` and `Tp`.

```lean
theorem schema_run_prefix_eq {n : ℕ} (d₁ d₂ : Tp n) (j : ℕ)
    (pre : ∀ i : Fin n, i.val < j → d₁ i = d₂ i) :
    ∀ k ≤ j, Run (S.service d₁) t x k = Run (S.service d₂) t x k
```

Instantiate `Uniform2752CoupledService.run_agree` with
`p0 := S.service` and the free-address set empty. Its `Uses`
premise is `uses_schema S`. On both sides apply
`Uniform2752CoupledSchema.run_eq` with the same empty set.
The `FreeNone` hypothesis for this rewrite follows by eliminating
membership in the empty set. This proves the prefix claim even if a
run has already finished.

## Preserve the installed copy and its key

Fix `u : S.P.space (Q - 6)` with `hu : S.B.usable u`,
`j : Fin (Q - 6)`, and a word `w`. Use
`S.B = S.P.expanded (Q - 6) S.back` by reduction. Write
`z := (S.P.link (Q - 6)).symm ⟨u, hu⟩`. Replace just
`z.2.2.2 : Tp (Q - 6)` by
`Function.update z.2.2.2 j w` and apply `S.P.link (Q - 6)` again.

The inverse formula for `Template.link` gives exactly the original
member, replacement table and spare, and the new suffix. In
particular the new copy remains usable, by the proof field returned
by `link`. Reducing the definitions of `Template.expanded` now
gives equality of layer, tree and labels. The halves can be carried
over unchanged. By `Template.flatten` and `stripPrefix`, the
original grid row and reserved prefix are unchanged, so the tag
and posterior head are preserved. The full tape component of
`gridObs` changes at the designated suffix coordinate.

Unfold `gridServiceP` to `(schema layer).service suffix`.
The prefix lemma applies since update at `j` preserves all indices
below `j.val`. If the old state at `j.val` was a fresh ask, the
new one has the same history, query and cache status. The history
has length `j.val` by `len_eq`, since an ask is live. At that
history `tapeAt` reads the updated cell and equals `w`.
The optional ordinary reply is unchanged because the schema and
its view at the common state are unchanged. The annotated history
uses the same posterior head and opening.

This supplies the two ordinary experiments at words zero and one
on the full grid. The desk-side fallback identification for the
matched copy and the cross-copy consistency tests still use the
installed response alignment.
