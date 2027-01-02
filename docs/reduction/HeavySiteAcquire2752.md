# Acquisition with slot-masked donor vectors

The Table ordinary inequality quantifies over every prescribed tail
set J, including sites not belonging to the slot. Suppose every term
with nonzero coefficient is supported on sites of the slot. If J has
a foreign member, no such term contains J and the acquisition is zero.
Otherwise the product of masked offers is the product of physical
donors. This permits the following three local estimates.

* Before j the support is a set S of available singletons, each of
  coefficient at most one. If J is empty, upper bound the sum by
  |S| times the maximum price. If J is a singleton in S, multiply
  that same bound by the donor 1/|S|. All other cases have zero cost.
  When S is empty no division or positivity assumption is needed.
* Between j and 36 use Layout.priced_sel. The physical polynomial
  need only dominate the retained coefficients on its valid monomials.
  Feed it the vector 2048·P, since its prices are in numerator units.
  Its hypothesis on designated sites is exactly the marker cap in
  probability units after cancellation. The H and donor rates are
  the two outputs of the same rounded tariff calculation.
* From 36 onward there are no outgoing edges by donor_window.
  For the unrestricted Table interface, use donor one on the slot
  and zero elsewhere. The unselected acquisition bounds every
  restricted one by inclusion. This changes no transport sum and
  imposes no extra selection price. Use EndTree.priced for the late
  marker family, adding the two singleton prices. The single
  far marker at 43 has a separate direct bound.
