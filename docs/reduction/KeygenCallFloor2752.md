# The 380724-call keygen prefix at 2752 bytes

**Paper proof at `cfa01e752f`.** For every hash function h and every
secret key sk, prove the input hkg of [security_inputs_fold](../../src/Uniform2752SecurityInputsFold.lean)

    380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms Alias29.U2752.images2752 .keygen sk).

The proof ends at the first parent record. No assumption about the rest
of the scan, termination, honest success, query distinctness or KeyEvidence
is needed. The new step for Lean is to carry the raw count through the
leaf induction. This note specifies that strengthening and its proof.
The existing [keygen_compressions](../../src/Uniform2752KeygenFloor.lean)
alone would give the wrong direction for a conversion. One HASH can
compress several blocks.

## 1. Estimate and stopping point

| Part of the prefix | Steps | Raw calls |
|---|---:|---:|
| Loader and call into the tree | 12 | 0 |
| Tree through return to 0x1158 | 29215287 | 380723 |
| First parent through its store | ≤ 61149 | 1 |
| Total | ≤ 29276448 | 380724 |

The target needs the full last call. There are 34 groups of 12 leaves
and one of 4. A group of size z draws z+1 coefficients by HASH and
then uses z leaves of 41 + 21·42 = 923 calls each. Thus

    34·(13 + 12·923) + (5 + 4·923) = 447 + 412·923 = 380723.

Stopping before the return to seek saves having to show anything about
the remaining 29 steps allowed in [HT3.Launch.keygen](../../src/HT3Launch2752.lean).
The step count is below [CYCLE_LIMIT](../../src/ShrincsGolf/Parameters.lean)
= 2^36. The parameter of execute here is fuel in instructions.

## 2. Recover the raw count at an exact simulation cut

Use [Alias29Sim](../../src/Alias29Sim.lean). For a mode m write E(s,i)
for execute m.image i s and C(p) for Contest.calls h p. Fix h throughout
a composition. The existing [PrefixCalls](../../src/Uniform2752KeygenFloor.lean)
asserts, for all remaining fuel f,

    C(E(s,f+i)) = C(E(t,f)) + b.                                  (1)

Here is the exact simulation rule needed twice below. Suppose a SimRun
from s with ideal p and step bound i has postcondition

    P(t,a) and cost = ⟨i,j,b,b⟩.

Then there exists t satisfying P(t,evalWithAnswerFn h p) and (1).
In particular the cycle and block fields can stay in the input, but it
is the **fourth** cost field that gives b in (1).

1. Cut the simulation at fuel i with continuation pure, as in
   [TreeLeaf.fixed_prefix](../../src/TreeLeafFixed2752.lean). Strengthen
   the relation of its local ExecSim witness to

       R(e,a,bl,ca) iff ca = b and
         ∃ t, e = ⟨.unfinished,t,j,b⟩ and P(t,a).

   Indeed the remaining fuel is i−i = 0. The continuation returns
   purely, so its two counts are zero. The relation passed to the
   continuation by SimRun0 uses cost.calls + tailCalls = b + 0.
   Charging the zero-fuel record gives exactly the displayed execution.
   The right computation reduces by bind_pure to p.
2. Evaluate that ExecSim with h. By `ExecSim.eval` the relation's ca
   equals hashCalls h p. By `ExecSim.hashCalls_eq` this equals hashCalls
   h E(s,i), definitionally C(E(s,i)) by
   [calls_eq_hashCalls](../../src/Uniform2752FloorBridge.lean). This
   proves C(E(s,i)) = b and fixes the unfinished state t.
3. The original `fixed_prefix` gives the evaluated execution equality
   for arbitrary remaining fuel. Its state is the same t, by taking
   zero remaining fuel and projecting the state of the resulting record.
   Thus we have `LeafMark.Runs m h s t i j b`. Apply the public
   [CallTrace.of_run](../../src/HT3LaunchImageCalls.lean) to get the
   ordered list on f+i as the list on i appended to the list on f
   from t. Take lengths. The length of
   [Uniform2752.Asked.calls](../../src/Uniform2752AskedReads.lean)
   is C by induction on the oracle computation. Both are zero at pure,
   and a query prepends one entry and continues at h(q). This counts
   repeated calls as well. Additivity of length and commutativity
   give (1).

The state at this cut may depend on h. It is fixed before f is supplied.
This order allows the next segment to start at exactly that state.

## 3. The strengthened leaf induction

Use the following proposition as the conclusion of the counting version
of each segment in [BranchChains](../../src/Uniform2752BranchChains.lean)
and [BranchTree](../../src/Uniform2752BranchTree.lean). The state predicates
are unchanged.

    For every h there exists t such that P(t) and
    PrefixCalls m h s t i b.

Here i is the step index and b is the final numerical index of the
corresponding segment. The cycle index j can be ignored. Equivalently
retain it and require Runs m h s t i j b on the same state as well.
The latter version follows from the ordinary execution equalities at
each step and §2. Do not infer this proposition just by projecting
[Seg](../../src/Uniform2752BranchSeg.lean), which records only steps,
cycles and blocks. Instead prove the strengthened conclusions by the
following inductions.

**Closure rules.** Zero steps give the initial state. A Steps witness
gives zero calls by `PrefixCalls.ordinary`. At a valid HASH with x5 = 0,
`PrefixCalls.call` supplies one raw call and the state writeHash s
(h (hashInput s)). Continue with the tail proof for this very answer.
Concatenation adds both step and call indices by `PrefixCalls.trans`:
in the first equality take remaining fuel f plus the second length,
then use the second equality at f. A postcondition implication keeps
the witness. Equality of indices permits substitution. These supply
the zero, steps, call_then, trans, steps_then, then_steps, mono and cast
operations used in the two source inductions. For call_then with a
block index on the right, also require the local equality blocks = 1.

**One chain.** In `plain_one` the mark, selection and header are Steps.
The established Ports and header_tree conclusion give op, mode and valid,
and query with mkQuery_blocks gives (hashInput q).blocks = 1. The answer
run consists of 11 ordinary steps for every answer. It restores Ready at
k+1 with the register and memory clauses used by the next round. Use the
HASH rule between these two pieces. In `fold_one` the route through the
pair precedes the header. Its preserved registers give the same ports,
and the identical block equality is proved again there. The answer tail
again gives Ready at k+1. Consequently both round types spend exactly one
call, independently of the values loaded or written.

Induct on the remaining rounds in `plain_rep` and `fold_rounds`. At
k = last d the remaining count is zero. Otherwise the round contributes
one and the induction at k+1 contributes last d−(k+1). The terminal
steps in `plainSeg` and `foldSeg` add zero. Hence `chainSeg` gives
last d calls from k = 0 for d < 13 and for 13 ≤ d < 22 alike.
The preparation in `chainOne` uses Steps only. The walk induction
starts with no chains at d = 22 and prepends one chain at d to the
walk at d+1, preserving Via0 and the next AtChain. By
[last](../../src/LeafMarkStore.lean) the sum for `allChainsSeg` is
41 for d = 0 and 42 for each of the other 21 digits.

**One group.** The entry and dispatch in `leafSeg` are Steps, so a
leaf spends 923 calls. In `leavesSeg` use the final leaf as base.
With another leaf remaining, Outcome0.next_leaf provides its entry.
Compose there and add 923. This gives 923·(n+1) when j+n+1 = size g.
Coefficient conversion in `groupSeg` adds zero. The product here is
923·size g even for the last short group.

For the preceding coefficient sampling in `partSeg`, apply §2 directly
to [TreeLeaf.run_group](../../src/TreeLeafPrf2752.lean). Its groupCost
has blocks = calls = size g+1. The obtained Coefficients and Preserved
are exactly the premises used to enter the group and retain the frame.
This accounts for the entire coefficient sampler, including its setup
and exit, once.

**All groups.** For g = 34, size g = 4. For g < 34, size g = 12 and
Part0.next supplies readiness and the seed for the next group. The
`groupsSeg` induction on 34−g adds the part counts in §1. The prologue
of `treeSeg` is ordinary. Its control and frame conclusions follow as
before from Groups0.control and Groups0.frame, because the counted
induction retained all their state hypotheses. Thus the strengthened
tree result gives Returned0 and (1) with i = treeSteps m and b = 380723.
The step identities are the existing [tree_prices](../../src/LeafTreeRun.lean).
No bound on the number of distinct packets has been used.

## 4. Instantiate the image and finish

Take [TopCall.keygen_leaves](../../src/TopCall2752.lean) with the signer
and verifier in images2752. Its 12 steps give the tree entry, index zero
and the seed from the invocation. Use the strengthened tree result with
m = .keygen. As in [Branch.midSeg](../../src/Uniform2752BranchLaunch.lean),
the returned PC is the saved link with its low bit cleared. The link is
0x1148 + 0x10, already even. We now have (1) from KeygenFloor.start sk
to a state v at 0x1158 with i = 12 + 29215287 and b = 380723.

Apply [HT3.FirstEntry.exact_run](../../src/HT3FirstEntry2752.lean)
with TopCall.keygen, that PC equality, TopHash.keygen and
Frames.keygen_firstTip. For some i′ ≤ 61149 and j′ ≤ 61296 the
postcondition gives the exact cost ⟨i′,j′,1,1⟩. This is the second
application of §2. Its single call extends (1) to 380724 at some
state w with total steps I = 12 + 29215287 + i′. This supplies
precisely the existential premise of [hkg_of_prefix](../../src/Uniform2752KeygenFloor.lean).

In detail, use remaining fuel 2^36−I. Since I ≤ 29276448, (1) gives the
full count as 380724 plus a natural number. The pure output wrappers
preserve calls by `FloorBridge.run_calls` and `machine_calls`. This
proves hkg even if the suffix fails or exhausts its fuel.

The same tree induction is uniform in mode. For the signer, use the four
entry steps and four caller steps of [loaded_signer](../../src/HT3LaunchSigner2752.lean)
and [Launch.signer](../../src/HT3Launch2752.lean). The PC after the tree
is 0x5818. Use the signer instances of exact_run. The resulting step
bound is 4 + 4 + 31165283 + 61149 = 31226440. This gives the same
call floor on each direct signing input, independently of keygen.

## 5. What remains to formalize

The call-counting cut in §2, the strengthened segment induction in §3
and the final composition are paper steps. The existing exact-cost
premises and state transitions are the suppliers. In particular a
formalization need not strengthen every use of Seg, which is also used
outside this prefix. The [arithmetic check](scripts/KeygenCallFloor2752.py)
enumerates only the 35 group widths and 22 digit lengths. It checks the
two fuel inequalities and the off-by-one boundary, without simulating
the machine or certifying the Lean proofs.
