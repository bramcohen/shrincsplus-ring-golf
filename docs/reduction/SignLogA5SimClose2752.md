# Closing an HT3 simulation at the signer link

Paper, pending review. This is an alternative cut to the one in
[SeekCalls](SignLogA5SeekCalls2752.md). It allows the first-pass simulation
to consume the first tip itself. Use the signer's restricted image throughout
the simulation. Let s be the entry to the remaining computation and u the
tree entry. Fix h and a successful model pair p.

## Endpoint rule

Suppose we have a common installed prefix from u to s, and
`SimRun restricted s ideal k P` with these properties.

* Every possible poststate has PC 0x1010, including model misses.
* For the actual value of ideal at h, P implies x10 nonzero and chosenPair p.
* Every query in the ordered evaluation of ideal at h is common.

Then TopAgreement holds. The first condition is uniform over answers.
The other two can be proved after evaluating at h. In particular this rule
requires no relation between k and the cap.

To prove the rule, specialize the continuation of SimRun to pure, with fuel k.
Use the relation on execution e and value a that there exists a cost c with
P e.state a c. At each continuation premise, forced fetch would put the
return PC inside the slice, contrary to its lower bound. Therefore the
remaining execution is pure for every residual fuel. At zero fuel it is
unfinished and at positive fuel it faults on fetch. Both retain exactly
the poststate, including after charging c. This proves the continuation by
the pure constructor. Eliminate right identity. Lockstep evaluation now gives
the endpoint relation and induction on the simulation gives equality of
ordered queries, including multiplicities.

This argument needs a cut where all residual executions are silent. The
continuation formulation by itself need not witness a variable-length path.
For example take a pure unit ideal and allow two poststates of cost zero
whose next instructions issue distinct valid hash queries. At positive fuel
a single continuation on unit cannot match both first queries. At zero fuel
one may include the start state as a third allowed poststate of cost zero,
so the zero-fuel conclusion follows from its premise. The resulting bound
zero says nothing about how a positive-fuel execution proceeds. For an
example where no allowed poststate is reached, take bound one and only the
two cost-zero poststates, distinct from the start which fails fetch.

## Transport

For arbitrary fuel j and start s, induct on j to obtain some n ≤ j and an
installed Prefix and TracePrefix to the evaluated restricted state with the
restricted query list. At zero use reflexivity. Fetch failure, halt, rejected
or unsupported ECALL and failed ordinary step all leave the state fixed with
no queries, hence also use length zero. Otherwise cutSite supplies the installed
fetch and excludes the return PC. Prepend the same ordinary step or the same
hash step answered by h. Charging leaves the state fixed, and the hash case
prepends exactly the hash input.

Apply transport at k and the query equality to get a common installed prefix.
Concatenate with the supplied prefix. As in WalkAgreement.top, compare to the
priced return at fuel the sum of both lengths. First return forces equality
of lengths, so the installed prefix fits the cap. Finish both traces at the
actual cap to obtain the stated registers, pair and common calls.
