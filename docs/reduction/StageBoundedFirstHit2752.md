# CERT.3.2.6.C — bounded first hits of the installed lower-layer stops

Given a finite start a at most L, take the first n at
or after a at which the stop predicate holds or n=L.
There is always a witness at L. The resulting time is
between a and L by the lower bound and minimality of
firstAfter. A hit of the sentinel records exhaustion
of the time horizon, with no success or failure implied.

For two traces with the same start, suppose their stop
decisions agree at all times through the reference hit.
Transfer the reference hit to the other trace. Its
first hit is therefore no later. At that possibly
earlier time transfer the other hit back, and apply
reference minimality. This derives equality of first
hits with different predicates whose decisions agree
only on the replayed prefix. The old common-predicate
result is the special case where equal prefix states
make those decisions agree.

For an installed lower layer, the candidate predicate
at n is terminal execution or the existing Stop at the
execution state. Stop includes a Following state for
the specified layer, an uncharged next Cut, and a
charged next Cut. Include the sentinel separately.
This construction does not classify the terminal or
sentinel branches as a completed stage result. The
scan checkpoint is the initial start; the HT2 stop
is the start of HT1, and the HT1 stop the start of
HT0. If an attempt stops at a next Cut or terminal
state, the subsequent lower stops also allow that
state. All three times are therefore nondecreasing.

When two worlds agree on the seed and scan replies
and their initial states, tree and mark agree, use
the existing stop_congr theorem. At every replayed
fuel the two interpreter states and exit flags agree,
so the stop decisions agree. Use the common preceding
start and the bounded first-hit comparison at each
successive layer. This supplies the stopping-time
argument once those reply equalities are recovered
from the transcript. It does not identify a search
entry with a particular physical cursor state or
establish the search cost through that stop.
