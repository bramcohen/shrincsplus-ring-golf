# Key queries in the two-pass top scan

## Approach

Prove the static query predicate `KeyWord` for the full tree of oracle
computations defining `KeygenTie.plan.lost`. This includes branches that
no consistent hash follows. Thus the key test only reads common coordinates
of the signing table and cannot read a message query.

## Estimate

There are two kinds of call in the scan. A tip uses a layer-three circuit
on three nodes and a join uses a layer-three circuit on two. Both have tag
zero and layer three regardless of indices or responses. The expected
number of exceptions is zero, even with the recovery pass enabled.

## Proof

Use `keyWord_wireCircuit` at the two queries. The bind rule for `QAll`
requires the predicate on the head and on every continuation. Induct on
fuel in the left/right fill, then on shape for the first pass. In the
recovery pass induct on remaining tips, fuel for the lazy join, and the
list of pairs in the batch. The node loop follows by induction on its
count. The pass decision, choice of root, narrowing of the pair and
missing-root test ask no queries. Apply `qall_root_layer` to include the
leaf computation and `qall_map` twice to reach the precise lost event.

Together with the physical frame estimate of
[SignLogWeighted2752](SignLogWeighted2752.md), this supplies the shared
key hypothesis of the weighted bound. Enlarge the union of the salt pool
and the joint footprint using `TargetStages.enlarge`. The row argument
may use all machine queries in that domain. The resulting tail for a
fixed message is at most 2^−395 since the key eligibility weight is at
most one. With the shared key allowance 717/2^142 this gives a total of
725/2^142 across 2^256 messages.
