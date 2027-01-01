# One survivor step at every exit count (6.2.2.13)

    theorem stepAt (v : List Nat) (x y i : Nat) :
      (step v x y).getD (i+1) 0 =
        v.getD (i+1) 0 * x + v.getD i 0 * y

At zero the answer is v.getD 0 0 * x. For a nonempty v=a::t,
the suffix of step is a map over zip v (t ++ [0]). Both inputs
have the same length. Within range i the right input is the next
coefficient, including zero at the terminal position. Beyond the
range all three defaulting lookups are zero. The identity is also
true on the empty list. Thus step on a polynomial counting a
population by its number of survivors exactly adds a new token with
x dying and y surviving choices.

For all incoming indices c and extra indices m the accumulator in
tail has polynomial

    repeated xx zz m (repeated 15 1 c p0)

where repeated x y n applies step with weights x,y exactly n times.
Prove the stronger fold statement for arbitrary polynomial seed,
output list and row function: the nth state consists of the seed
advanced n times and the initial output appended to the flatMap
of all rows evaluated at their own advanced seed. Induct by peeling
the last element of List.range. Apply to the inner loop first, then
the outer loop. This also determines multiplicities and ordering
of the retained tail cells.
