# Fresh tag presence from the existing row count

`ReaderRow7Suffix2752.usable_tag_of_fresh_some` consumes
`∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true`.
This premise follows from the existing normalized row counts in
`ConcretePopulationSpec`. The proof does not construct the
row-count witnesses.

## Exact statement and finite-count reduction

With the section parameters of `ConcretePopulationSpec`, the
desired source theorem is

```lean
theorem ConcretePopulationSpec.fresh_some_of_rowCount
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)) :
    ∀ e, S.fresh' e = true → (S.tagRow_fresh e).isSome = true
```

For the proof let `T := (tg a Q input sel).T`,
`F := ConcretePopulationSpec.F a Q input`,
`D := domain a Q`, `R := Fin S.dk.N`, and
`E := Rows T a D R`. Use the following three filters of the
finite row set.

```text
old    := {e | eligible F T a D R e}
fresh  := {e | S.fresh' e = true}
tagged := {e | (S.tagRow_fresh e).isSome = true}
N      := Fintype.card E
```

Install `S.neFin` for `Nonempty R`. Then `Pool a D R` is nonempty
by `pool_nonempty`, and `Tickets T.p` is nonempty by `tickets_pos`
and `leaves_one T tg.rep_tags`. Hence `N > 0`.

The existing premise `S.hdead` gives `tagged ⊆ fresh`. Indeed
an element of `tagged` cannot have `fresh' = false`. It remains
to compare the two cardinalities.

## The fresh count

The row permutation from `S.same'` restricts to an equivalence
between the subtype `old` and the subtype `fresh`. Use
`matchedPerm2752_spec` and unfold `oldEligible` for the
restriction. By `Rows = Tickets T.p × Pool a D R` and
`countDead` with last argument `fun z => usable (F (T.key z))`,
the count of the complement of `old`, as a rational, equals
`lostMass F T * N`. Thus

```text
card(fresh) / N = card(old) / N = 1 - lostMass F T.
```

The lemma `tag_total` with the forward tag input's
`rep_tags`, `hu` and `full` makes this value `∑ b, T.w b`.

## The present-tag count

For each tag `b), use `S.freshRowCount b b r H`. The first
argument is an initial slot and can be chosen to be `b` within
this summand. Sum the equality over `r : Starts` and `H : DigTab`.
These are finite function types. Each of the two tabulated
probability distributions has sum one by `ev_const` and
`expectedValue_def`. Distributing the finite product sum gives
`castQ (T.w b)` on the right.

On the left, the joint head filters partition the rows with tag
`some b`. For each row that has this tag, exactly its own
`obsHead_fresh` contributes. Reorder the finite sums, use
`Fintype.card_subtype` and the indicator of each row, and combine
the common denominator `N`. Move `castQ` through the sums using
`ENNReal.ofReal_sum_of_nonneg` after `Rat.cast_sum`. This yields

```text
castQ (card {e | S.tagRow_fresh e = some b} / N) = castQ (T.w b).
```

Sum over `b`. The tag filters partition `tagged` because each
present optional tag has one value. If the tag type is empty,
both sums are empty and `tagged` is empty. No global tag or
initial-slot witness is required. Apply `ENNReal.toReal` to
the final equality and use nonnegativity of both sides to get
`card(tagged) / N = ∑ b, T.w b` over `ℚ`.

Cancel `N` with its strict positivity. This gives
`card(tagged) = card(fresh)`; use the subset inclusion and finite
cardinality antisymmetry to obtain equality of the filters.
Membership gives the stated result.

Apply `usable_tag_of_fresh_some S` to this result. It gives
`h_usable_tag` on the actual grid. Combined with the existing
idle direction it identifies the none-tag branch with unusability.
The argument uses the supplied joint counts; it leaves the
posterior count construction, reply consistency and fee and
mark coverage as proof obligations.
