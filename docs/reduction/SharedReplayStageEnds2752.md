# Installed shared stage endpoints

The shared tail uses `s.val+1` stages for stratum `s`. Choose
`Next n` for an HT stage `n < s.val` as the existing `StageEnd`
predicate at layer `layerOfNat (s.val - n - 1)`. For the final
Owner stage `n = s.val`, choose `Issue.Opening.Typed`. A final
pass then takes place at the successful typed Owner return, before
the output path whose block cost is zero.

## Transport the stage predicate through its context

At sample `g`, the context `ctxOf sk top m i r0 g` yields the
same entry, keyed tree and keyed mark as the actual run. Its
representative hash agrees with the sample on the seed
(`seed_agree`) and on the *answer* at each hash's own scan
coordinate (`index_agree`). A witness of `StageEnd` consists
of a starting `ScanAt`, the selected place, the `Following`
state and its tables. Transport `ScanAt` with `scanAt_congr`
using the seed agreement, and substitute the scan answer in
`selectPhys`. The last two fields refer only to the carried
machine data. Reversing the two agreements proves the other
direction. The transported stage predicate therefore recognizes
exactly the same physical endpoint as the one over the sample
hash. It needs no agreement on other hash queries.

## The served end conditions in the stage chain

Let `e n` be the existing first-stop times, for either the
above choice of `Next` or another choice with a typed final pass.
If all `s.val+1` stages pass, the last pass gives openness
and a typed successful return at `e(s.val+1)`. Earlier passes
at indices below `s.val`, through `quietC` at stage `s.val`,
exclude every eligible next cut between the current cut and
that endpoint. Apply `shared_owner_output_unit` and
`shared_owner_output_price` at the endpoint. This supplies the
exact `hend` of the conditional tail chain.

For a reached failure at stage `n`, the bound
`shared_successor_value_le` leaves only a same-level ready event
when `j.val = 14`. If the endpoint has reached fuel, terminated,
or is the rejection entry, `quietC` and
`shared_successor_value_le_at_stop` prove the quote bound.
In the remaining open case, `FailC` gives `readyC`, which
transports to the two concrete cut predicates by `readyC_iff`.
The incremented `Ready` case is impossible because it would
be at level 15. The rejection cases are already handled.
It suffices therefore to rule out a same-level `Ready` at a
reached final-level failure endpoint. This is the one extra
machine condition for `hfailV`, independent of the charged
pass and fail probabilities.
