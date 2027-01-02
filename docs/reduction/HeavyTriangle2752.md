# Twenty-five digits for the complete stop-44 calculation

The terminal numerator num44(c,r) vanishes outside c+r≤4. The same
is true after applying any suffix of lanes since each successor
coordinate is at least the old coordinate. Use the reverse index

    d(c,r) = 24 − 6c − 5r

on that triangle. In 24−d the quotient by five is the total c+r,
and the remainder is c. Encode num44 on these fifteen positions
and put zeros on the ten unused positions. The extra and join
dependencies now have offsets five and six. At total four the
index is less than five. Both shifted products therefore supply
zero, precisely the missing two continuations. At smaller totals
the exact predecessor indices are d−5 and d−6. Unused positions
can receive values but none can feed a valid position.

Start at this table. For each lane with integer rates (a,b,c)
multiply by a + b B^5 + c B^6, keeping only the remainder modulo
B^25. Use any B strictly greater than 2^57 times 4096^n. By the
digit bound of HeavyPackedLanes, after i multiplications every
digit is at most 2^57 times 4096^i. This argument still includes
unused positions. Remaindering leaves every digit below 25 intact
and sets higher digits to zero. The digit at d is consequently the
lane functional at (c,r) times 1020^5 times 2048^i, by induction
on the list. At the end extract digits 24 and 18. At n=45 the
stored size is 25 digits instead of 2209. The same reduction does
not hold at stop 40, where selection counts above four can pay.
