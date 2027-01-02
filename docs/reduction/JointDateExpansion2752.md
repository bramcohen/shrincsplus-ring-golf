# Restoring each extra date separately (6.2.2.13)

Let J be the subtype of Fin 4 enabled by the support bits. With
the target digit fixed, P j is digitObs at birth j+1. For m
extras and arbitrary rational test F,

    repeatObs (sum over J of P) m F =
      ∑ d : Fin m → J, nestedObs P (List.ofFn d) F.

The initial functional is exactly choicesObs from the rank table
by splitting the four-day sum into the enabled subtype and its
complement. At m=0 the only date assignment is the empty function,
including for empty support. At m+1 use repeatFront and split each
date assignment by its head and tail via Fin.consEquiv. The outer
single digitObs commutes with the sum over tails because each of
its two averages is a finite sum divided by a constant. Apply the
induction hypothesis for each possible atom from the head. This
is an ordered sum with repetitions. There is no factorial here.

The same commutation moves the sum outside a fixed prefix of
forced and entering digit observations. This justifies summing
the extra date assignments after grouping the histories with
the same other positions. Histories on forbidden dates still
need to be excluded by the support proof.
