# Recover the paid cascade from the measured leaf

Use the setup of Snapshot.paid_receipt_cascade with a fixed
launch and arrival at w. Drop the RingCut premise. Write y for
the shifted posterior table, C for paidBase hb I and p for x.p.
Assume the following.

* The physical hash has the coefficient and schedule witnesses
  of fitted_entry_success_of_matched. Its direct replies agree
  with the reference. For all three layers the undo reference
  agrees at the endpoints specified there.
* rec3 hb C y = some b₃, and readTarget w equals the value of
  outCarry 3 at b₃ and p.2.2.2.
* rec0 hb C p.2 y = some b₀.

Then there exists a physical RingCut for x,d,w and
(result x .ht0).2.2 = (ownerCarry hb C p y).val.

## Inverting an actual selection

For any Cylinders J l, select v = some b implies
∃ r, success r b ∧ matchesBlock r v. Split on the existential
in select. The negative case contradicts the displayed equality.
In the positive case use the selector's own witness and injectivity
of some. This direction needs no fresh choice of the output.

At any layer l specialize this to paidCylinders using
tau hb (layerNumber l).val (treeNumber p l) y and the given
incoming residue. At a real entry with that target, use the
matched record in fitted_entry_success_of_matched. At an index i
satisfying row p l = i.val this proves PaidStep with output
(b i).val modulo newCT (layerNumber l).val. In particular this
is a statement for every qualifying entry before the real search
is selected.

## Identifying the intermediate records

Apply Step.next_some_clear to rec0 and then to the resulting
suffix selection, as in clear_ownerCarry_of_rec0. This gives b₁
and b₂ with their selection equalities. The three incoming
indices in order are p.2.2.2, p.2.2.1 and p.2.1. The outgoing
indices in order are p.2.2.1, p.2.1 and p.1.

At each step unfold next. Rewrite the tag by mapping the preceding
some equality. The bind now reduces to the paid selection on the
block of y, at the corresponding incoming outCarry. At ht2 the
paidBase representative fixes only the last coordinate, at ht1
only the last two, at ht0 only the last three. This is sufficient
because the address and tagged tree depend only on these retained
coordinates at each layer. The physical row used for the output
is always that of p, never the zeroed coordinate in the representative.

Apply the preceding PaidStep implication three times. Its residues
are exactly the successive outCarry values by definition. Apply
ringCut_of_paidSteps and rewrite the final residue by
clear_ownerCarry_of_rec0. This proves the claimed reverse implication
for the paid layers at a fixed launch. Initial setup, owner success
and the final signing return remain separate.
