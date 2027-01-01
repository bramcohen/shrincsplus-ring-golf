# Two prefix obstructions and a joint replacement

Stage paper 55e8226a09 versus Cylinder, HTCouple and OwnerCouple
at b3a4551ff4. Exact examples by finite enumeration as given below.
These are witnesses against sufficiency of the paper premises.
They do not assert an installed RV64 counterexample.

## The stopping cut

Take a fixed key and one unread query q with replies 0 and 1. At time
zero the ready history is empty. At time one the machine has queried
q. Take the fresh predicate to be reply = 1. Put tScan and every
later paper cut at zero, with constant successful stage flags. The
two histories at the chosen cut agree even with full state included.
The read set is empty, a subset of {q}, and all times are monotone.
The fresh event has one member out of two, whereas the sole prefix
atom has two. The missing direction is exactly hscan_in_tScan.

Repair locally by stopping after the read, recording its answer and
the ordered earlier scan histories. A first-hitting rule on histories
has identical hitting time on any replay of the stopped history:
each earlier test is false and the final one true. With fixed scan
query and actual inclusion, agreement on the prefix forces equal
selection. To use Cylinder as written, additionally show that its
runAt equality entails the required history tests (hscanAt_local and
hstop fields). Equality of just final machines would be insufficient
if the reply were overwritten. Alternatively index cylinders by the
whole ordered transcript and prove replay directly.

## Universal completion

For a degree-zero quarter vector of length five let a stopped trace
use just index zero, reply zero. The old array completions (0,1,2,3,4)
and (0,0,2,3,4) pass and fail the single-list test respectively.
In embedOrc the tip has unit oracle and its five distinct input
positions are filled by chooseInj. Thus even the embedded five outputs
in the second completion repeat the same node. The spare cannot fix
either copied position. The analogous two-entry HT final-word list
uses (0,1) and (0,0). The inverse exchange leaves unused slots free.
No predicate of this observed trace can coincide with the full tests.
This refutes the proposed equivalence, not the HT cost inequality
on its own. OwnerSite also has no coordinate for each intermediate
unary degree. Do not identify it with the paper's eight-degree tape.

## A replacement inequality

On a fixed cylinder let x denote the unread physical product, y all
independent initial slots and spares. Include auxiliary discard slots
for intermediate calls (including the first hash of a double tip).
Use each fresh physical coordinate and target at most once, generating
the next request from previously copied replies. Stop before a duplicate.
Replay from targets in order and undo swaps. This is a permutation of
the enlarged product. Keep all targets through replay, then integrate
the discard factors out of any bound that ignores them.

For physical success E and cost C, full-array test G and ideal bound
J on the exchanged product, assume E and G imply C ≤ J. For any
threshold t and R ≥ 1, by splitting the indicator before averaging,

    Pr(E and C ≥ t) ≤ Pr(¬G) + R^(-t) E[1_G R^J].

Here E in front of brackets denotes expectation. For the owner include
Goodn of the embedded tape in G. Fairness prices its bad mass and
the good integrand on the correct marginal. For HT drop G only after
the comparison, then use residue density. For a moment interface keep
the good submass E_y[1_G] at each x, charging the complement separately.
This avoids a universal quantifier over unused slots. It does not
bound the unrestricted moment by adding a bare probability.

Gaps for installation are the transcript decoder and unique schedule,
domination on joint good outcomes, and a bad-mass budget compatible
with the surrounding stage composition. The current pointwise hdom
and hcost signatures cannot simply consume the split inequality.
