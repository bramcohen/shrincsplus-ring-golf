# Heavy batch proof repairs at 4add96e02d

Keep theorem statements, resolving two ambiguous names at their intended
types. No new bounds are required.

## ClosePool.get_fees

The old proof ran out of memory in the kernel at the declaration of
get_fees after 106.27 s (69.48 user, 6.74 system, 16,777,478,144 B RSS).
The log does not attribute the peak to an individual tactic. Split
the proof at theorem boundaries so comparing the two different
updated lists never asks for definitional equality of their prices.

1. Prove the join charge equals the leave charge separately. With
   bit = 2^(t%4), join produces bit :: (active ++ retired), and leave
   produces active ++ (bit :: retired). The reversed middle permutation
   gives the required order. Apply markPricePerm to explicitly typed
   lists, and LastRank.oracle_eq at the function level.
2. Prove price selection for a Check by four cases, keeping charge
   opaque to the case proof. Three are reflexive. Leave uses congruence
   of multiplication by w on the join/leave equality.
3. Apply that selector to v.check, rewrite moveRateEq and
   LastRank.oracle_eq, then use the definition of updated. The center
   of masked s m is definitionally s.center.

HeavyRankOracle took 23.11 s and the other five short module attempts
took 16.21–42.57 s including imports. Allow 25–60 s total for the
single file with three small proofs, assuming the conversion blowup
is removed. This is a planning estimate. No measured improvement is
claimed before queue verification.

## Other diagnostics

* In dated_bound reduce the let bindings in baseFee before splitting
  the conditionals. The remaining factors are at most 2 and 4.
* In combine_digit unfold digit in small before rewriting the modulus
  and quotient of the combined low digits.
* In Final.bounds record the Boolean equality (r.last % 4 == 0) =
  false from the nonzero remainder. This forces the extra bit to zero.
  Case splitting the next flag gives at most one extra high position.
* In RouteDigits the predicate is Cover.legal on integer endpoints,
  as in routes. The other legal expects a natural argument.
* In LargePort use the Forest.Physical.piece of exactClasses, indexed
  by Fin 9. Specify the date t.val+36 in late_exact before proving the
  lower bound. The grid offsets are 28 for i and 36 for j.
