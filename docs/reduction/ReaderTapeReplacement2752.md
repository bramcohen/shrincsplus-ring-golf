# The two-word consistency test on a full paid tape family

This transcribes the response part of ReaderTwoWords2752. Let
`withTape c d` replace only the tape in a `VisibleDesk.Copy`.
Write `ruleAt c es q` for `c.ordinary.rule es q emptyView`.
The answer is `(ruleAt c es q).getD (tapeAt c.tape es)`.

## Realize both fallbacks at the same occurrence

Two tapes that agree below j give the same run state at j. At a
common state at step i, `len_le` bounds history length by i.
The schema family satisfies `uses_schema`, so equality below i+1
makes the grants, signatures, and read responses equal at that
state. Apply `step_agree` and induct. This is the plain-schema case
of the existing run agreement argument.

A `Fresh` witness gives a live ask at some j less than n. A live
run has history length j by `len_eq`. Updating the tape at
`⟨j,hj⟩` to any word w leaves that state, its cache test, its
annotated history, and the optional rule result unchanged. Its
new fallback is exactly w.

## Exact comparison

Let `AllTapes C` mean that for each i and tape d some index has
copy `withTape (C i) d`. For a fixed visible key `(b,E,q)`, let
`OptionalWordAt` use the same guard and occurrence as `WordAt`
and record `ruleAt` in place of the fallback and final answer.

```lean
theorem words_iff_optional (full : AllTapes C) (b : B)
    (E : List (Entry sz)) (q : Query) :
    Compatible (WordAt C b E q) ↔ UniqueAt (OptionalWordAt C b E q)
```

From compatibility take the option a that realizes every recorded
answer. Replace each occurrence's current tape word by zero and
one. The prefix result and `AllTapes` give both occurrences at
the same key. Thus a and the optional rule result have the same
`getD` at zero and one. A none gives (0,1), while a some gives a
constant pair. Hence the options are equal. Applying this to any
two occurrences proves uniqueness. Conversely choose their common
option by `unique_iff`, defaulting to none at an empty key.
Its `getD` gives every answer, so `compatible_iff` applies.

For the installed paid-copy constructor, replacing `xs i` by
`{xs i with suffix := d}` keeps member and head fixed. Its
compiled tree, seeded schema, tag, digest and lookup are
unchanged. Thus the family indexed by `I × Tp (Q - 6)`
satisfies `AllTapes` with the same I coordinate. Applying the
criterion to a grid-indexed family still requires transport to
that full tape family. The criterion leaves optional-word
equality and sign-receipt equality as source facts to prove.
