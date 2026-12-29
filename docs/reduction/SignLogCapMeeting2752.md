# Matching a priced search to an ordered visit

A prefix that ends at an offer need not stop at the first offer. Retain
a second prefix for the interpreter whose stops are the offer base and
miss instruction. The priced search and the ordering argument can now
supply independent endpoints. Running both stopped prefixes with the
larger fuel gives the same state and step count. A miss on the priced
side cannot coincide with an offer on the ordered side.

Keep two invariants. One tracks blocks and ordinary work. The other
tracks the remaining offers with no cost annotations. On resumption both
invariants apply to the same callback successor. Sum the two remaining
cost bounds to get the fuel component of Ordered. The check enumerates
small budget splits including zero work. The Lean theorem requires the
first-stop property on the search side and the visit invariant on the
ordering side.
