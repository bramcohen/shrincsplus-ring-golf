# Keeping different picks with the same footprint separate

Use the finite set of successful pairs from HeavyPaidDates. Write
the prior of each pair as its tape mass times its marker coefficient.
Present every root by a finite menu of codes, with footprint U(c)
and nonnegative coefficient w(c). Include the root identifier in the
code. Its Donor.Root coefficient on U is the sum over codes with
footprint U. In the first menu the code stores both ordered lists,
without the injection. Other codes specify individual ordinary picks.

Take the root menus newest first. Form all lists of codes by a product
with the tail and cons. For one pair test each code on its own physical
trial. At the first root require equality of the two lists to the term's
lists. Their coefficient then pays the marker coefficient. At ordinary
roots the sum of passing coefficients is at least one by the physical
coverage lemma. Consequently the product of the root sums pays the
marker coefficient. By induction on the list the product of these
sums is the sum of products of coefficients over passing code lists.
Multiply by the tape mass and interchange the two finite sums. For each
code list the inner sum now contains only the tape masses of the pairs
passing all its tests. In particular no marker coefficient remains there.

For any such list recursively take the union of its footprints, failing
if the suffix has failed, if the current footprint meets the suffix,
or if an edge from the current footprint can end in the union. These
are exactly the tests in Donor.integrate. For a nonnegative terminal
bound F, suppose the inner sum is at most F of the union on success
and zero on failure. Then the whole column is bounded by integrate F.
To prove this, expand integrate by induction. At a cons regroup its
coefficient by the codes of that root using sum_filter and swapping
sums. The new terminal function applied to the suffix implements the
two extra tests above. Multiplying by the head coefficient and summing
over the product gives exactly the code-list expansion. Thus two
different picks with the same footprint are both paid, without
requiring a terminal continuation that remembers the choices.

In the application use cappedDirect times the common read factor as
F. For each passing list choose one witnessing label per ordinary
footprint site for each pair. There is no need to sum multiple choices
of this witness. The chronological bound only needs to recover the
pair from the names and the tapes for a fixed list. That list fixes
the ordered marker lists, the names recover their injection and the
guard assignment, and the ordered arrivals recover the permutation.
The matching cap is independent of the chosen list representation.
