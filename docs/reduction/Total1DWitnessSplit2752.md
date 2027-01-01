# Separate the packed witness's two large checks

The historical Linux process compiling Uniform2752Total1DWitness
peaked at 13.8195 GiB with the same source as integration-0101.
The original witness checks a conjunction at the fixed arguments
(7, 422, 1095, 20994, 3432, 35, 24000).

With K = 2^24000 and L = psi1DU 422 20994 3432, the first check
is that L.sum^(2^7) is strictly below K. The second check
constructs the same packed power using seven modular squarings,
extracts coefficient 844, and compares the two original integers.
The first predicate does not use the packed power. The second
predicate does not depend on the proof of the first. Their common
inputs and both comparisons are exactly the corresponding terms of
check1DK after unfolding the lets. Put each predicate and its proof
in its own worker.

For witness, change the goal to the two named boolean predicates
and the three unchanged domain guards. Rewrite with the two
imported proofs. The remaining three checks are elementary bounds
on the fixed integer inputs. The result has precisely the existing
witness type. Keep both downstream proofs unchanged.

Measure both independent checks and the original module. The
coefficient check still evaluates all seven squarings. If that
one check exceeds the memory limit, add a smaller checked
representation of that computation before adopting a split.
