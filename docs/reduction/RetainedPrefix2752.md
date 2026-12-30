# A prefix bound for adaptively named requests at 2,752

The chronological sum of [RetainedContact §§3–4](RetainedContact2752.md)
allows the identity of a future label to depend on earlier choices.
Use the following product invariant to pass from tapes to that sum.

For a fixed account and static choices, the input is a finite set of
records. A record includes its tapes, the injection on the marker list,
the labels of paid sites and guards, and all the arrival orderings.
At a prefix, retain the possible values of each individual tape in
a separate finite set. This is an upper bound since membership in
separate projections forgets correlations. The current cap of a label
is a nonnegative number M such that its remaining tape mass is at most
M. For a label released at date s require the stronger inequality that
each specified remaining suffix has mass at most M / 2^(45−s). An
unused outside label retains its owner as an extra key, with cap
1/(u−1) per owner. These are the `Donor.TapeCap` inequalities.

At a request, group records by the next chosen label. In each group
only that label needs a new set and cap. For a prescription at date
t followed by b fixed turns, a released label at site y has rate

    #{v < 2^(t−s) : (2^(t−s) y + v) mod 2049 = z} / 2^(t−s+b).

For an unused outside label the numerator instead counts pairs
(owner, v), excluding the center owner, with v < 2^t. Its denominator
is (u−1) 2^(t+b). These follow by grouping the common suffix by its
intervening bits, using the injectivity of the binary encoding.
A continued run supplies just its fixed bits, at rate 2^(−b).

For a leaf, distinct records with identical names must differ in at
least one tape. Project into the product of the final sets, and sum
the product weights. This costs at most the product of final caps.
For a branch, multiply the cap of the chosen label by its rate and
sum the inductive inequalities over the choices. Thus the initial
product of caps multiplies the recursive `Retained.suffix` sum.
A branch assigned rate zero must contribute zero. No independence
assumption about the grouped records, future misses or negative tests
is needed.
