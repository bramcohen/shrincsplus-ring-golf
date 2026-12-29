# Untouched memory through a complete bucket

Each scan writes the root cursor. The callback protects the record
area, and the subsequent reload writes no memory. At every reachable
scan the root is unchanged. Thus induction on the number of completed
callbacks gives equality on the protected area except for the cursor
doubleword. The empty exit writes only that same doubleword.

The step field is also unchanged until the empty exit. Consequently
each bucket advances the draw index once, independently of its length.
The check covers all possible lengths including the empty bucket and
verifies the separation of each state word from its record area.
