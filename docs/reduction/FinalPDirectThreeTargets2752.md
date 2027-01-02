# Five root lanes suffice for the three FinalP security targets

The installed security entry can already consume the 99
`ScalarCell.TBounds` propositions at `Targets.tgt33).
The current route supplies them through a full product receipt,
a root comparison at every lane through 48, and
`CellDataV.tbounds`. The following proof supplies the same
targets from fewer root obligations. It is an alternative
provider for the full rank and cell cuts, preserving the
same images, reader law and numerical bounds.

## Restricted root comparison

For a fixed chosen cell (k,i), let q = i.val+1, and keep the
original `nuLawProd k q (j.val+1)`, `ZProd k q` and
`wRoot (Event.width k) q j` for j : Fin q. Write F_j(theta)
for `fee1` with that fixed law and amount. Set t16, a, b and
C to the existing CellCommon values and the positive unit cap
`Load.unitCap k`, respectively.

The numerical producer can supply a nonnegative upper table L
whose root comparison is only

```text
forall j : Fin q, forall r in {0,14,15,16,17},
  F_j (Th t16 r) <= C * L(j,r).
```

For j.val below eight, prove the comparisons on the corresponding
supported root states. For other j, the existing route uses the
scalar-tail bound, so a replacement still needs those scalar
comparisons, or a proof paying their weighted total.
No root is dropped solely because it is outside the first eight.

In addition the producer must certify these three readout bounds,
where (m,H,f) is `tgt33 k i`:

```text
sum_j w_j * L(j,0)                         <= m
sum_j w_j * (a * L(j,14) + b * L(j,15))     <= H
sum_j w_j * (a * L(j,16) + b * L(j,17))     <= f
```

These bounds use the original physical root weights. The current
`ExactReadout` already computes these expressions for its old
table. A new table needs only the three inequalities.

## Derivation of the original targets

For theta = 0, `Th_zero` turns the lane-zero premise into
`F_j(0) ≤ C * L(j,0)`. Apply `hfeeAt_prod` at zero, weight
the inequalities by the nonnegative w_j, and take C out of
the sum. The first readout gives the first `TBounds` target.

For d = 2 and d = 0, `Th_shift` and the identities for a,b,t16
give

```text
(1/2)^d * Moment.width = a * Th t16 (16-d) + b * Th t16 (17-d).
```

Both lane thresholds are positive and ZProd is nonnegative.
Apply `fee1_secant` to F_j using the same conditioned law in
both terms. Apply the two supplied root lane comparisons with
nonnegative weights a and b. This is `root_fee_env` with its
two actually used premises, yielding
`F_j((1/2)^d * Moment.width) ≤ C * (a * L(j,16-d) + b * L(j,17-d))`.
Apply `hfeeAt_prod` at that common threshold, sum with w_j,
and use the second or third readout. This is exactly the
remaining two targets of `ScalarCell.TBounds`.

The state and law remain tied to the same j in every term.
The argument avoids forming a full `CellDataV` for the chosen
cells and does not use its all-lane `bounds` theorem.
It reduces the root claims for the eight physical roots from
8 * 49 to 8 * 5 per chosen cell. This does not restrict a
rank transition's internal lane range. The checked successor
support and whatever internal r values those five roots need
must still be proved.

## Two consumer boundaries

Use the existing `security_images2752` with the direct target
provider, in place of the `SecurityClose2752` call through
`Narrow.security_images2752_rankStep`. This is the necessary
consumer migration to price the full rank cut. A new rank
instance that keeps the old theorem is the narrower cut.

The target assembly imports `Uniform2752Security2752StoreUAC`,
which imports `Uniform2752ColumnsCellData`. That latter module
defines both the old Product-page-dependent `columnsD` and
the target-only `columnsD3`. For the full cell cut, place
`chosen` and `columnsD3` on the target-only side with the
same definitions, and route the `security_2752_threeLane`
assembly through it. Leave `columnsD` and its store-UAC
theorem available to any old callers through their original
route. The new producer then needs `hfeeAt_prod` and the
root laws, the five root caps, the scalar-tail comparison, and
the target readouts. Import those through providers that do
not pull the original checked product pages back into the
new certificate closure.

The existing exact product-table and rank constructions are one
way to establish the narrower root comparisons. Using their full
import closures offers no saving. The pilot needs a small
five-lane envelope, its actual support and its scalar-tail rule
on one width-16 and one width-32 chosen cell. The combined
full rank and full cells footprint may only be counted after
both consumer paths change and replacement imports are checked.
The paper proves the five-lane sufficiency and identifies the
interface. It leaves the new root-cap producer and kernel
budget open.
[Priced cell cuts](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296192896) · [Narrow rank caveat](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296186152)
