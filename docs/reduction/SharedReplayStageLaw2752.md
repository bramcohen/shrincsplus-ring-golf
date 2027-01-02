# Stage coefficients and observed widths for a shared tail

Fix a shared stratum `s : Fin 3` and level `j`. The stages
remaining after the shared prefix are indexed by `n < s.val+1`.
For `n < s.val`, the sheet stage is `k = s.val-n`. Thus stratum
two has HT1 then HT0, stratum one has HT0, and all three end with
Owner. At the Owner stage use the same scalar width cap
`Zmax = sharedWidthCap` as in the shared sheet.

Use `stageA k, stageF k` for the HT coefficients. The Owner
coefficients are `Zmax * ownerCoeffA0Q` and
`Zmax * ownerCoeffF0Q`, interpreted as reals. All are nonnegative.
Take `v = nextValAt quotes15 j` and `Yout = priceQ 154`.

Working backward, the Owner value is
`Zmax * (ownerCoeffA0Q * Yout + ownerCoeffF0Q * v)`.
Each earlier HT stage maps `y` to `stageA k * y + stageF k * v`.
Expanding the one, two or three updates gives exactly
`sharedSlope j s * sharedWidthCap + sharedOffset j s`. This
is the `Chain.back` premise of `TailEstimates` with equality.

## Width is fixed on each shared stage observation class

The stage observation is a pair of the earlier stage-end times
and `obsC` at the current stage start. In `obsC`, the context
stores both the keygen view and the scan reply. Equal stage
observations therefore give equal keyed marks and equal scan
replies. The place comes from `Digest.pick mark reply`, so the
picked place agrees whenever it is present.

For a sample of kind shared, exclusion is false and the physical
selector takes the shared branch, whose width is
`Uniform2754.Calls.Digest.width p` for the picked place `p`.
The history can affect exclusion or the shared stratum, but it
cannot change that width on the shared event. Hence `widthAt`
is constant on the intersection of each stage observation class
with the shared event. This needs no further history equality or
nonempty condition outside that intersection. It permits using
the Owner estimate at the known width `w`, then increasing its
two nonnegative coefficients by replacing `zWidth w` with
`sharedWidthCap`.

## Separate pass and fail estimates

For a stage observation class, let `E` be the intersection of
the class with the reach event. Split the successful indicator
according to its good-event predicate. Apply the existing
`stage_succ_fail_split` twice, with continuation values
`(1,0)` and `(0,1)`. These specializations give separate
bounds `(ordBound + hardBound * badCap) * mass(E)` and
`(hardBound * failCap) * mass(E)`. At a reached stage endpoint,
`StopC` is exhaustive for `PassC` and `FailC`, and the two
are disjoint by their definitions. Therefore the failure indicator
on the reach event is the complementary pass indicator used by
the splitter. The split requires the four remaining conditional
inputs on that same shared stage class: ordinary weighted price,
pointwise hard cap, bad-success mass and fail mass.
