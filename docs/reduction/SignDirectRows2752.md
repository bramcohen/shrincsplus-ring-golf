# From fresh stage fields to the signing retry rate

## Approach

Use the four field predicates on the painted table. Count a field
only when its stage is at or below the sharing stratum, with all
four eligible if no address is shared. The actual lock is the union
of the base, the seed and the footprints of earlier failures.

## Estimate

Ineligible fields cost zero. An eligible field costs at most its
stage share by the conditional first pass and the exchange of its
block inside the redraw. The selected fresh term is therefore at
most sumShare, and the existing two digest estimates give the
history-dependent ceiling.

## Proof

Split disjointness of a stage block into base, seed and a condition
for each record. Apply FirstPass.toLocal on each painted table.
For coverage recover the actual failed stage and nonce from the
retry. The selected place is unique. Stage composition exposes
the stop and replay makes the corresponding stage eligible. Its
field membership is the remaining image implication. Take a union
over the four indices and apply the scalar average theorem. No
block, field law or loss estimate is needed for an ineligible stage.

## Actual salt

The coverage implication needs only the nonce computed on the painted
table at the current index. Use that nonce explicitly. This lets the
row event depend on the current salt without quantifying over other
salts that the machine did not use.
