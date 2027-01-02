# Removing terminal substitution from the full ordinary bill

Write y = putCols k f (a,r) tag. Keep the recipe d fixed in the following
identity, including its date and any freed slot.

    plainPins (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
        (tag : Pins J) (ok : Guarded k f a r) (d : Recipe k q)
        (frames : ∀ i, (d.slot i).frame = ⟨outer (Event.path k r) i.val,false⟩)
        (sides : ∀ i, (d.slot i).side = 1-(Event.turn r 43).toNat) :
      plainBill d y.1 y.2 = plainBill d a r

All ordinary digits are the vector projection of draw, so substitution
preserves them. The 44 turns and sites through 44 agree by turnPut and
sitePut. Thus Resolves and the D and O visits agree for every slot, even
the visit at t+1 = 44. First markers have day at most 27+1+8 = 36.
An early grid marker has day at most 35+2+7 = 44. Thus both occupied
sets agree. For late terms, forestPins gives equality of the occupancy
tests for each term of the fixed forest. Combine these equalities in the
three scalar terms, grid sum and forest cardinality of slotBill. Apply
congruence to the product and the first marker table.

For the actual source take d from the changed draw. Its frames are the
required ones by placementForward and outerPut, and its sides agree by
turnPut. With forcedGuarded and fixedProjected this gives

    forcedPlain (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
        (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
        (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
        (a : Bucket q) (r : Ticket)
        (nz : forcedDraw (fromTickets k q lo hi menu) c u z t f a r ≠ 0) :
      forcedDraw (fromTickets k q lo hi menu) c u z t f a r =
        plainBill ((fromTickets k q lo hi menu).get y.1 y.2) a r

Here tag consists of the two helper column lists of t and its target.
This moves the evaluated price to the original tickets. It does not
move the recipe choice. That distinction avoids assuming independence
of classical choices from overwritten columns.
