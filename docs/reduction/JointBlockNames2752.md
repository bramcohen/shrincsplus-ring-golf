# A block name embedding (extraction)

Fix the outside path data k,a,r and a block start t. Let

    B(t) = ↥(centersAt t) ⊕ Σ i : Fin 4, ↥(arrive (t+i)).

Map either summand to the underlying label. This is an injection.
For arrival i, fresh at prefix length i makes it disjoint from
every entering center and every arrival j<i. Thus equal names
force equal tags and, for arrivals, equal dates. Subtype
extensionality suffices on each remaining fibre. This proof
allows a label to occur in several blocks.

Its image is exactly the entering centers union arrivals over
four dates. For d ≤ 4 every center at t+d belongs to that
image by balance on the prefix of length d. The same proof on
the smaller prefix, with the centers disjoint from arrivals
and old exits disjoint from the endpoint, gives the stronger
test on each label l:

    l centered at t+d iff
      (l centered at t or some arrival at t+i with i < d)
      and l did not exit during those d turns.

Specialize Law.vector_law to the eleven B(4b) and these label
injections for any per-block test on target and named digits.
The outside data must already be fixed before averaging. Nothing
requires these injections to agree between distinct blocks.
Splitting each arrival cohort into the named compulsory token
and the ordered extras will only reindex this same domain.
