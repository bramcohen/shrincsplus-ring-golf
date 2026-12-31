# Match owner selector bits and capture degrees

W21.177 on 629cec0ca, NonceOwnerMenu2752. For two receipts use

~~~lean
theorem Receipt.Shared.turns (same : l.Shared r) :
    Row.half.side l.tipAt = Row.half.side r.tipAt ∧
    Row.quarter.side l.tipAt = Row.quarter.side r.tipAt
~~~

At each receipt specialize Retained.menuTurns to Held.left.
The proof uses only the input field of KeptCopy at slots 0x1440
and 0x1448. Both addresses are below 0x18f8. The two extracted bytes
therefore give Forward.direction at indices zero and one. The tip
changes only x17. Rewrite by Shared.accepted and compare the bytes
by their natural values before applying the Boolean test.

For any pair of logged fronts for the same two payments take a and
b to be their first seek states. For j < 2, Retained.menuDegrees
on each front and launch gives MenuMiss.degree a j = MenuMiss.degree b j
by Shared.accepted. The left ready.parameters.digits bounds it by 7.
