# Bound the physical offer clock using the observed prefix

Let `A` be the screened acceptance test at the A5 entry carry. Let `P`
be the list of physical offer answers on a successful lower report and
let `R` be the priced answer list, of length `O`. The native status
relation writes `P = D ++ [a]` with `A` false on `D` and true on `a`.
For the deterministic price bound the coupling only needs to establish

```text
P.take O = R.take P.length.
```

This asks for agreement on the common prefix and makes no assumption
about which list is longer. If `P.length > O`, then `D.length ≥ O`.
The first `O` entries of `P` all lie in `D`, since the single accepted
answer is one entry later. The prefix identity now gives
`R = D.take O`. Every answer in `R` therefore has a false screened test.
This proves the inclusion of a successful price overflow in the old
prefix miss event, when the physical and ideal prefixes agree.

Conversely, if `R` has a screened hit, that inclusion gives
`P.length ≤ O`. Reducing the same identity now gives
`P = R.take P.length`, hence `P` is a prefix of `R`. The screened clock
lemma then identifies `tries` on `R` with the installed offer count.
This use of the clock does not require a physical credit bound by `O`.

For the eventual probability estimate the existing `stage_bad_sum_le`
already includes `(1 - stageHitQ s) ^ O` as the old prefix miss term.
The deterministic inclusion needs no new coefficient. A proof of its use
on the signing cylinder still needs the installed root-order coupling
that yields the common-prefix identity and the independent word answers.
The separate failure budget uses the full physical limits for stages
zero and one.
