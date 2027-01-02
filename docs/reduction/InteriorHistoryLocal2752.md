# Immediate exit surcharge at a non-arriving near witness

This repairs the proof of `Uniform2752InteriorHistoryLocal.single_exit` on
green-base `309123b2b06c`. Its statement and the first, supported-exit case
stay fixed.

Write `c = exitCost x (j+i+1) s z` and `n = s-j`. By definition the surcharge
of this recorded exit is `max (c-1) 0`. The existing proof splits on `1 < c`.
In that branch `cost_support` locates the exit in
`12 ≤ n ∧ n < (if triple then 14 else 18)`, so `exitUnit triple n = 1`.
Its cost cap proves `c-1 ≤ 1`, and the other argument of the maximum is
also at most one.

In the complementary branch, `c ≤ 1`, so `c-1 ≤ 0` and the surcharge is
zero. There are exactly two cases for the interval predicate above. Inside
it, `exitUnit triple n = 1`, hence `0 ≤ 1`. Outside it, `exitUnit triple n = 0`,
hence `0 ≤ 0`. This explicit split avoids asking the simplifier to resolve a
symbolic Boolean interval after unfolding `exitUnit`.

Lean transcription target: replace only the last `unfold exitUnit; split` in
`single_exit` by a `by_cases` on the interval, followed by `if_pos` or
`if_neg`. No new premise or definition is needed. Queue validation and axiom
lines remain pending.
