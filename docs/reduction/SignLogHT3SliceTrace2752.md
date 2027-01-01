# Recovering the signer trace from a simulation at 2,752

Use J, b, the cut, and the live paths of SignLogHT3AbstractRoot2752.
The following conversion is independent of the search algorithm. The
reason to include the return instruction in the simulation is that
SimRun quantifies over continuations. It gives no intermediate state
directly, and the machine can fetch again at the offer address.

## Contract

Suppose SimRun J s A M P, where A has result type α. For every possible
postcondition P t a c with c.steps ≤ M require

* t.pc = 0x1010, and
* D t a, for some relation D on states and ideal answers.

The PC premise must cover failures as well. For instance take A to be
fullPass T and let D t a require Success E t (l.val,r.val) only when
a = some (l,r). A miss can return with flag zero and has no success
obligation. If the program returns a narrowed pair instead, keep the
original answer in A and narrow only inside the postcondition.

For any h there exists t with D t (evalWithAnswerFn h A) and a live
path from s to t of length n ≤ M avoiding cut and 0x1010 at all sources.
On image there is a Prefix and a TracePrefix for cut, of this same
length and endpoints, with query list exactly calls h A.

## Closing the continuation

At every t as above, fetch J t is none. A successful fetch would by
slice_fetch put 0x1010 at or above b. Apply SimRun0 at fuel M and
continuation pure on α. Use relation R e a _ _ given by D e.state a
and e.state.pc = 0x1010. In the continuation obligation split M -
c.steps into zero and successor. At zero, execute returns unfinished
with state t. At successor, the failed fetch returns failure with
state t. In both cases charging changes only costs. Thus ExecSim.pure
discharges the obligation in either case. Simplify A >>= pure to A.

ExecSim.eval now gives both conclusions on the final state of execute
J M s. The same ExecSim proof gives equality of the two lists of calls
under h by structural induction. Two pure programs give empty lists.
At query_bind prepend the identical query q to the two lists given by
the hypothesis at answer h q. Quantify over R for this induction since
the recursive relation charges a block and a call. This proves equality
with order and multiplicity, including repeated queries.

## Recovering the prefix on the original image

Induct on fuel F, generalizing s. Write e for the evaluation of execute
J F s, and assume e.state.pc = 0x1010. Prove the live path and both
prefixes with length at most F and query list calls h (execute J F s).

At zero, the state is s and all three paths are empty. At successor
fuel split fetch J s. A miss has the same empty paths. Every successful
fetch lifts to the identical instruction on image by slice_fetch, with
source PC ≥ b. This rules out all three forbidden addresses. A stopped
ECALL or ordinary fault would leave the final PC at this source and is
therefore impossible. For a valid hash, the recursive initial state is
writeHash s (h (hashInput s)). For a successful ordinary instruction
it is the result of ordinaryStep. Charging preserves the final state,
so in either case the recursive PC premise follows. In the ordinary
case mapping charge preserves calls. In the hash case binding the
query adds precisely hashInput s at the head. Prepend one transition
to the live path and compose the corresponding Prefix and TracePrefix
one-step lemmas with the recursive prefixes. The new length is at most
F. Substitution of the ExecSim call equality proves the contract.

## Application and cost

The slice can start anywhere above all forbidden addresses that covers
the simulated code. At b the four Matched.Blocks fields transfer by the
same drop lemma as TopCall.Code. For a leaf prefix supplied separately,
compose its live path, Prefix and TracePrefix with the result. Use the
abstract bind equation for calls to identify the concatenation. The
FixedSegment price lemma applies to the concatenated live path even
when the simulation allowance M exceeds the target. A proof of the
postcondition for only one branch does not suffice to close SimRun.

Implementation needs three small independent proofs, one on ExecSim,
one case split on remaining fuel for the continuation, and one induction
on symbolic execution fuel. Factor the two one-step prefix compositions
out of the induction and state the charge and call-list identities
generically. Never normalize execute at a concrete positive budget or
expand image.code. The cost depends on the interpreter cases, independent
of M, the number of hash calls and the number of heap nodes.
