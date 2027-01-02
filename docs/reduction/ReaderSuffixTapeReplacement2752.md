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

## Identify the desk fallback on the joined tape

The pointwise tape equality for a matched atom has this type in
`Uniform2752.Reader.SourceObservation`.

```lean
theorem panel_suffix_joinTape_apply (Q : ℕ)
    (pre : Tp (min 4 (Q - 2))) (suf : Tp (Q - 6))
    (i : Fin ((Q - 2) - 4)) :
    ReaderService.Panel.suffix (joinTape Q pre suf) i =
      suf ⟨i.val, by omega⟩
```

The index `i` gives `6 < Q`. Hence `min 4 (Q - 2) = 4`.
Unfold `Panel.suffix`, align `i.val + 4` with `4 + i.val`
by `Fin.ext`, and use `joinTape_tail` at `i`. The conversion
`BitVec.ofFin` reverses the conversion to the tape's `Fin`
word, as in the left inverse of `tapeSplitEquiv`.

At a live suffix read `j`, use `tapeAt` and the history-length
equality to apply the result at `i.val = j.val`. For the
channel's enlarged history the same equality follows from
`Panel.current_at`. Thus the desk and paid copy both use the
new word when the desk observation is the atom
`paidAtom Q xs pre` of the updated copy. This proves the
fallback equality for that atom including the four reserved
launches.

## Identify the matched copy observation

Take the concrete `P = S.P` and the pair grid index `i` with
`hu : S.B.usable i.1`. Define the following data, using the same
`fresh'` and `same'` as `S`.

```text
z := (P.link (Q - 6)).symm ⟨i.1, hu⟩
t := z.1
y := freshAtMember F T a D Q R' fresh' same' t
pre := (stripPrefix T a D Q R' t.val).2
suf := z.2.2.2
```

Reduction gives `t.val = (P.flatten (Q - 6) i.1).1.1`.
The definitions of `gridRow`, `gridPrefix` and `gridSuffix`
therefore reduce to the stripped member, `pre` and `suf`.
For `H := S.obsHead_fresh`, apply `freshAtMember_head` to
identify `H y` with `S.obsHead (gridRow … i.1)`. Unfolding
`gridObs` then gives the tuple
`((H y).1, (H y).2, joinTape Q pre suf)`. This is the
`paidAtom` for the matched copy built from `(t, suf)` in
`Uniform2752NonceMatchedCopies` at 67952c9964. The same
calculation applies after replacing the suffix coordinate.

For tags use `liftedPerm2752_row` under `S.tagRow_fresh`.
Unfolding `tagRow_of_perm` gives
`gridTag … S.tagRow i = S.tagRow_fresh y`. An observed equation
`gridTag … S.tagRow i = some b` therefore identifies the tag with
`b` in the freshly matched row. A global matched copy labeling must
agree with `S.tagRow_fresh` on those present rows.

These identities supply the argument to `Panel.suffix` and the
visible tag in the read test. The installed signer digest equality
and cross-copy consistency predicates remain separate inputs.
