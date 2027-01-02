# RL-12. Build the placed book with a seed-indexed retained record

Fix a private draw. Its seed coordinate is chosen before the source
table, using the flat seed/salt split when this is the posterior
draw. Use a single paid calls record for the failure law at all
coins. The retain set may depend on the private seed.

## Normalize only the reference values

For an original table x and raw ticket b, let N_b x be obtained by
installing b at reference key zero. At a coefficient request the
value is determined by b alone. At every other coordinate it is
unchanged. Therefore agreement of x and y at a coordinate implies
agreement of N_b x and N_b y there. At a coefficient coordinate the
last agreement holds regardless of x and y.

Keep the union of the ordinary paid focused footprint at x and the
fixed-seed posterior footprint at N_b x. Store the values of N_b x
at all retained coordinates. This keeps the original key used for
measured failure tests distinct from the normalized reference used
by the service. The guard of the paid policy also retains the
distinguished chain addresses.

Suppose an edit agrees with x at the original union. Paid focused
replacement preserves the first part of the union. Pointwise
agreement survives N_b at the second part, so seedFoot_laws
preserves that part as well. The union and its stored values are
therefore identical after the edit, with the raw ticket and coin
unchanged. In particular the Snapshot used to compute the physical
service is identical.

Let y be the table obtained by reading the retained map and filling
its undefined values by zero. The snapshot reference restricted to
D is N_b y. On each retained coordinate, N_b y agrees with N_b x.
At coefficient requests this is because both installations use b.
Elsewhere y already equals the stored value of N_b x. This gives
kernel comparison between the normalized original and the actual
reference on the chosen seed fiber. It does not require the
arbitrary original x to already contain b's coefficient words.

## The actual placement

Use the same physical service builder and route rule as Factory:
a source coordinate is sent to its image under the reference
address permutation exactly when it is unretained and that image
is in the actual free cells for the selected column. The send map
is injective where defined because the address map is a permutation.
If an edit agrees at every no-send coordinate, it agrees on the
entire retained union because every retained coordinate has no send.
By the freeze argument the snapshot is then identical. The service,
computed free cells, and send map are all identical after the edit,
giving Placement.stable. Complete that placement by the established
padding construction.

On a padded leaf, the routed projection agrees with the original
un-normalized key table on no-send coordinates. It agrees on the
ordinary paid footprint, which is contained in the retained union.
Use focused_replace with the fixed paid calls to obtain LocalRows
on the new book. Thus the established joint and discarded laws
apply to this producer. They need no equality with the ordinary
Factory.norm or comparison across different seeds.

The posterior kernel comparison constructed here is at N_b x and
the snapshot reference, not at x and the snapshot reference.
Connecting an installed row at x requires proof that the affected
paid/decoder observations agree after this normalization, or an
installed parameterization using N_b x as its ordinary table.
The free cells, genuine completions, bids, and weighted coupling
to the final installed grid still require application evidence.
