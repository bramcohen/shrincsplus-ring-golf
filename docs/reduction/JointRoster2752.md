# Fixed roster projection

Work at one draw a,r with z = (I,o), a column tag t and an injective
roster f as in JointPinned2752. For a guard tuple b define tagGuard by
the same three column lists as tagAt using b in place of x.guardPerm.
Let rosterOK b assert offsetWord b = o, tagGuard b = t and Records f
on the terminal centers and b.toList.

    rosterUnique (h : rosterOK k u z t f a r b)
        (h' : rosterOK k u z t f a r b') : b = b'

Both lists equal the same right half of f. List lengths give the same
Fin 5 index, then indexing the lists recovers the underlying functions.

    fixedProjected (S : Source k q) (c : Case) (u : Trace11)
        (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
        (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket) :
      fixedDraw S c u z t f a r = rosterBill S c u z t f a r

The bill vanishes unless matchBase and there exists a rosterOK b of
nonzero fourth mass. On success it equals firstBill times the 44 slot
bills, with no factorial. To see this, replace preGuard in the fixed
sum by h! times the ordinary mass using orderFactor on nonzero members.
Extend the filtered sum to all descriptions with the admitted key, trace,
initial set and rosterOK predicate. Extra terms have zero mass.

On the event apply sumFills. The key, trace and initial set pass to the
base by trace_fill. The only remaining predicate on the choice is rosterOK
on its fourth coordinate. Factor the first three sums by the finite product
rule and arrivalExact. If no allowed tuple has nonzero fourth mass the
last sum is zero. Otherwise rosterUnique isolates b, its length is h by
offsetWord, and orderMass is 1/h! by the nonzero test. Cancellation is
legal for h = 0 as well. Apply firstExact and slotExact using the event
facts. Off the event the original mass vanishes identically.

This is an exact projection on the changed draw too. Substitution into
forcedDraw keeps the event and occupancy predicates on that changed draw.
