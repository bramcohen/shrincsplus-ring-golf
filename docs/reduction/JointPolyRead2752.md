# Recovering the survivor law at one exit (6.2.2.13)

    theorem polyRead (xs : List Atom) (v : List Nat) (a h : Nat)
        (e : ∀ B : Nat, evalAt B 0 xs = a * poly B v) :
        mass (counts h xs) 0 0 = a * v.getD h 0

Avoid extending an identity on positive arguments to zero after
a cancellation. Instead set ys = times a (lanes v) and take
s = weight xs + weight ys. Both weights are strictly below 2^s
by s < 2^s. By induction on v and generalizing the starting index
k of zipIdx,

    encode s (digitsOf (v.zipIdx k)) = (2^s)^k * poly (2^s) v.

A head contributes (2^s)^k times its value. Apply induction to
the remaining indices at k+1 and factor out the common power.
Thus e at 2^s, applied with k=0 and encodeTimes, gives equality
of the two encodings. Extract digit h by readMass on both sides,
then apply coeffTimes and laneAt. The arbitrary large base is
only an existential proof device and is never evaluated.
