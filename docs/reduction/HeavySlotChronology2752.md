# Obtaining the H2m chronology from physical rows

Fix a nonempty set J of passing rows with the same list key and a
successful collection A. Split the inputs in two parts.

* The site and rate assumptions specify ownership, absence of roots
  on R, the physical edge, width and load, positive live denominators,
  bounded deductions, the age regime on the chosen large list, the
  physical paths and peak bound, the two special geometry witnesses
  at 35 and 43, and uniqueness among rooted ordinary sites.
* Supply a bijection from picks to the first footprint with its
  physical roles, frame points and chronological rank. Supply the
  sink equivalence with arrival dates after sorting within blocks,
  guard shifts, and deductions. The first footprint is inside A
  because its front code occurs in cs. Off that footprint deductions
  vanish on A.

Sort A union R by date and then deduction. Pull both equivalences back
along the resulting enumeration. Disjointness ensures Design and the
rank hypotheses give Classes. In particular, ordinary arrivals are
numbered in sorted order even when their original draw indices are
permuted. Transfer point and role facts by the two inverse equations.

Choose the name vector using names_exist. Its Decodes and the
common-key modes determine the marker before the ledger as in
HeavySlotModes. Apply ordered_base with the resulting placement.
Use the zero-exit ledger of this base. Its order is the enumeration
we started with and its dates are the physical dates, so locate_slots
applies directly. Support gives RootSites and the root condition for
the waived mode. Apply table_of_design with safe_slots. Now chronology
takes the ledger, locations, table, status and age. This removes
every name, positional, prefix and visit witness from the hypotheses.

For a complete schedule specialize to J = activePairs. The passing
test is a projection of membership. Recover the common key and A by
Book.schedule and apply the argument above. The result remains
conditional on the two groups of physical assumptions, independently
of numerical tariff verification.
