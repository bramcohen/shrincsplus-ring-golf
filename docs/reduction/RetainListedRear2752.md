# Computing the two mask operations in the rear table

The rear rows first search the four positions and then enumerate
the selected positions in order. With an arbitrary predicate these
operations use a classical decision. At a finite mask use the
membership test directly. This makes the empty mask return no first
position and the empty list of positions, so that the initial ticket
has weight one at the origin. In particular this accounts for the
first nonzero entry in the load-six rear check.

Induct on the search list. At the head both searches return the
head if it belongs to the mask. Otherwise both search the tail and
the induction hypothesis applies. For the enumeration, at each
position split on membership to see that the two Boolean predicates
agree. Applying list filtering gives the same list with the same
order. Substituting these two identities in either row formula leaves
all branches and the ticket arithmetic unchanged. Function equality
therefore allows the same rewrite on the entire input of a card
validation.
