# One enumeration of paid slots for menus and rates

Filter the increasing list of all 44 slots by membership of their
values in Paid.before and Paid.afterSet. Each list is strictly
increasing. Every earlier element is below j and every later element
above j. Their concatenation is strictly increasing with or without
the intervening first slot. Reversing gives the order required for
the code collection. Deleting j gives a duplicate-free ordinary list
whose members have paid dates. Conversely every paid date appears,
since it is below 44 and distinct from j.

Projecting the ordinary list to natural dates preserves injectivity.
If the ordinary heights are unitRate at these slots, the product of
heights over the two lists is the product over the paid finset,
hence exactly the ordinary cost by Paid.partition. This includes
empty lists and avoids division by any individual height.

Every code choice from the reversed list includes one pick from the
first menu by induction on choices. In any nonempty passing fibre
that code is a first list pair. The equality test therefore recovers
the same ordered lists for every member, independently of the
ordinary picks. No choice of helper injection is needed for this step.
