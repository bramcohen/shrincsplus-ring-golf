# R.12.2 optional reply equality and the desk test

[ReaderTwoWords2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/55892c9f9adf0f869451bb153144282f3ba425d3/docs/reduction/ReaderTwoWords2752.md)
gives the full-grid replay argument. Its local test can reuse
`VisibleDesk.Compatible`, `UniqueAt` and `compatible_iff` from
`Uniform2752NonceVisibleChoice`. Work at one fixed visible key.

```lean
theorem getD_zero_one_injective :
    Function.Injective
      (fun a : Option Wd => (a.getD (0 : Wd), a.getD (1 : Wd)))

theorem compatible_iff_unique_optional
    (reply : Option Wd → Prop) (word : Wd → Wd → Prop)
    (realized : ∀ d y, word d y → ∃ r, reply r ∧ r.getD d = y)
    (zero : ∀ r, reply r → word 0 (r.getD 0))
    (one : ∀ r, reply r → word 1 (r.getD 1)) :
    Compatible word ↔ UniqueAt reply
```

Two some values are equal when their first coordinates agree. Two
none values coincide. In the mixed case, equality of first
coordinates sets the some value to zero, and equality of second
coordinates sets the same value to one. The two words are distinct.

For necessity, take the common optional desk answer `a` from
`compatible_iff`. For every occurring optional reply `r`, applying
the desk identity to both supplied occurrences gives
`a.getD 0 = r.getD 0` and `a.getD 1 = r.getD 1`. Injectivity
identifies `a` with every such `r`. For sufficiency, use
`unique_iff reply none` to choose a common `a`. For each
`word d y`, `realized` gives a reply `r` with `r.getD d = y`.
Rewrite by `a = r` and apply `compatible_iff`. This includes
keys with no occurrence.

For `VisibleDesk.Tests.words` take `word := WordAt C b E q`.
Define `reply` by the same occurrence binders at the visible key
with the optional ordinary rule result before fallback. The
pointwise paid-copy read equation supplies `realized`. The full
grid must supply the two occurrences on the same key and with
the same optional result. The change of tape uses only the
current suffix coordinate. Keep the previous coordinates,
posterior head, member, initial slot and halves, and carry the
state equality to the current read by induction on the earlier
steps. Restricting to copies without both replacements would
still allow the sufficiency direction.

For the sign field keep `UniqueAt (SignAt C b E m l)` from the
existing tests, with absence included in the optional payload.
Padding and framed replies continue to use their respective
tests. With these witnesses, `VisibleDesk.realizable_iff` gives the
matched desks. The concrete cross-copy reply and sign equalities
remain inputs to this reduction.
