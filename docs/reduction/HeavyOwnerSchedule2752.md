# Scheduling each physical tape for (3)

Use the conditional measure of HeavyOwnerTape. Fix the full vector f
of chronological contact names, including all additional A requests.
For each label i project the record prices along f to a list of the
prices at which i itself was selected. The advancement of the record
state uses every name in f even in this projection. The product of the
projected list is labelPrice by induction.

Work on the entire fibre W of allowed tapes for i. Use a fixed horizon
D of 44 on a tested column or 45 otherwise. There are three starts.

* On S the initial run prescribes directions throughout [0,u), for
  0 ≤ u ≤ D. Apply tape_advance with a singleton code, starting with
  the unit cap from center_cap. This leaves cap 1/2^u at u.
* Off S with no contact prices there are at most uWidth−1 possible
  owners. On each fibre with owner fixed the owner cap is a unit-key
  cap of 1/(uWidth−1). Sum tape_total over the complement of the target
  owner. This also covers the empty tape family.
* Off S with at least one request, let the common first site have
  date t and let [t,u) be its run, t ≤ u ≤ D. Charge a first price
  at least labelBudget(width,t). By tape_first and fresh_le_budget
  the cap at u is at most this price divided by 2^(u−t).

For each later request take the actual leg from the preceding stop
to the new start, strictly positive lag, with fixed sites at both ends.
The next fixed directions occupy [start,stop). Assign a price at least
leg.mass. Applying tape_leg multiplies the current cap by at most that
price divided by 2^(stop−start). Induct to the end and apply tape_total.
This proves the one-label mass bound by the projected product times
2^(−b_i), where b_i counts only prescribed directions. A run extending
over a block boundary counts continuously. An immediate release has
empty direction interval unless its entry bit was specified.

It suffices to check Σ b_i ≥ L + Σ_z extra_z for each realized f,
where L is the history read length. Thus the scale product is at most
bits(plan)/2^L. Sum over exact tape and name fibres as in HeavyNamedRecords
using the local mass bound directly. This gives the chronological
assignments bound with the initial probability removed. The local site,
direction and price premises must hold on the same fibre for each i.
In particular no conditional independence is assumed after selecting a
name or observing a future miss.
