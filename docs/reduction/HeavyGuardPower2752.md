# H2m terminal guard from sixteen intersection counts

This supplies the guard input of HeavyWordRates using the existing
four predicates Contacts.Masks.supplies and splitGuard. Take the
six residues 512,513,1024,1025,1536,1537 of RetainedContact §8.
Use target site zero. A center column has displacement zero.
An additional draw is one displacement and one column. Repetition
is allowed in each type. Translation by any target site preserves
each supply predicate by PhysicalRanks.suppliesAdd.

For each target column y and set I of requirements let A(y,I)
count center columns supplying none of I and B(y,I) count additional
draws supplying none of I. For fixed ordered center and additional
tuples let M be the requirements still missing. Then I⊆M precisely
when every draw avoids I. Thus the count for c center draws and n
additional draws with I⊆M is A(y,I)^c B(y,I)^n, by distributivity
over functions. This works for c=0 or n=0 because there is a single
empty tuple. Apply HeavyWordMask.exact_count at desired mask ∅.
The resulting integer is nonnegative and counts exactly Guard.
Summing over y once gives D(c,n). The formula only takes sixteen
powers of pairs of counts per target, reusable at every c and n.

Use D(c,n) / (1020^(1+c+n) n!) times (r/2048)^n for the n-th
term, n=0 through 4. The 1020 is the proved column cardinality.
The offsets are summed inside D. There is no division by six.
Clip the total at one only after summation, using the separate
unrestricted bound. The result is nonnegative and increasing in r.
The contact comparison that supplies r is separate.
