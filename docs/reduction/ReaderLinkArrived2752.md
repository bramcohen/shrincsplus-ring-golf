# Admission after a completed signing execution

Fix the signing image im, hash h and a nonrejecting Issued.Path
from s to a specified state t. There is a list qs with PrefixCalls
h im s t qs. Induct on the path. At next the stated equality
identifies the two states and zero cost and the empty list work.
For steps prepend steps_calls by PrefixCalls.trans. For hash
prepend hash_calls and rewrite its input using QueryAt.input.
The three rejection constructors have a proof of False.

Suppose now the initial execution at CYCLE_LIMIT has exit unequal
to unfinished. For any k, admission at the initial state for k
follows by raising k to k + CYCLE_LIMIT via more_fuel, commuting
the summands, and applying calls_stable. Initial admission then
gives signer membership. A returned signature suffices because
run_output_isSome_iff forces the successful exit.

At any state t reached by Arrived from tailEntry, take the prefix
length n above. A query of execute K t occurs on the right side
of the prefix decomposition of execute (K+n) tailEntry. By the
preceding argument this is a signer query for any K. In particular
if Arrived x.entry x.h x.t holds and Chain x d w l before holds,
compose with Chain.facts.1 to get admission of before at allowance l.
Apply covered_receipt. Neither the prefix length nor the layer
allowance needs to be subtracted from a global cap here. Completion
is essential to this argument. For a zero budget, an execution
starting with a valid hash call has no queries at the cap but one
at budget one, so extending an unfinished run backwards in this
fashion would be unsound.
