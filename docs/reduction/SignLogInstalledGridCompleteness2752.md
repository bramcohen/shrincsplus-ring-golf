# Honest completeness and coverage of the reader's verification calls

These are separate claims with different quantifiers. Use W8
6ec9f6fc9e for the 15-payment image and W9 1fc3f812d2 for CapIssue.
The SignLogCode2752, SignLogImage2752 and SignIssueWire2752 sources
agree at both pins. Main 1095d9782 uses the older SignerLog.sub.
The reader arguments below concern the capped submission S only.

## 1. Exactly what is needed from Completeness

By ShrincsGolf/Statements.lean, for each fixed sk the probability
of everyMessageSucceeds sk with a random oracle must be at least
1−FAILURE. The oracle is common to all messages. There is no
quantification over submitted forgeries here. The use in
Uniform2752ReaderLogAssembly.retained_transfer is a deletion of
honest failures. Separately, the footprint hypothesis covers the
queries of everyMessageSucceeds. On a retained table use
[Draw.readback](../../src/SignLogInstalledGridPath2752.lean)
to pass from the finite restriction to actual sign success and
the bytes read back on the full hash.

### Status at the cited revisions

“Lean” below identifies source declarations. I have not built the
combined branches. The target is `images2752_complete_tie` in
SignLogComplete2752, with the capped `SignerLog.sub` via `sub_eq`.

| Input | Available evidence | Remaining obligation |
| --- | --- | --- |
| Common key path and budget | Lean at opus-d1-keytie 47fc33371, Top2752KeygenTieFull, gives `tie sk`, `tie_hm`, `tie_fits`. Top2752KeygenTie agrees with W8. | Take b to be budgetOf at any fixed key. All numeric projections used by budgetOf are constant in sk, so hb is reflexive after unfolding. Transport to the log image as in step 1. No further estimate. |
| Issuance and verification | W9 Lean gives the conditional `issue_key_rows`, the halt adapters and the common verifier. SignLogS11Fields2752 gives the paper argument for selected records and packing. | Prove the actual startup split and paid execution. Identify the winning records, salt and bytes with those in the successful halt. Include physical rejection on every inactive successor. A proof for reference candidates alone leaves this implication open. |
| Key loss | Lean gives the conditional lost_bound and numerical comparison. SignLogTopLoss2752 gives the paper construction of the enlarged footprint and 411 draws. | Formalize the prefix invariance of the padded, deduplicated draws and delivery through recovery, including failed half-steps, to get EmptyRoot on every miss. No independence between sites is required. |
| Per-message tail | W8 Lean gives the capped estimate, physical_stages and the conditional row and boot conversions. LogCompletenessReview2752 at 767316cd0 reviews the paper route. | At every covered enlargement prove nondraw order, event estimates and prepared execution for all four active rows. Show the actual boot and paid continuation imply stopping at the moving limit. Termination alone gives no such failure-event inclusion. |

### Producers and the common key witness

* Opus D1 supplies the tie. W2 supplies the following specialization.
  Top2752KeygenTieFull is byte-identical at 47fc33371, W8 and main
  1095d9782. Use it **at W8** together with SignLogComplete2752.
  Take b = budgetOf (tie 0). Its four entries are 12,
  380723 + 59570 + retryBlocks, 37602250 + 4·rootBound +
  4·retrySteps + 0, and 104. None depends on sk. By retry_numbers,
  retryBlocks ≤ 1000000 and retrySteps ≤ 14000000000. Thus at
  rootBound = 2027799506 the bound in Keygen2752 is at most

      130·(1440293 + 3) + 12 + 37602250 + 4·2027799506
        + 4·14000000000 + 104 + 1 = 64336038871 < 68719476736.

  Use tie_fits 0 for this strict inequality. For each sk apply
  path_of_tie_log to tie sk and tie_hm sk. Its budget reduces to b.
  This gives the path argument to images2752_complete_log directly.
  Rewriting images2752 to sub by sub_eq gives exactly the run
  argument to W9's issue_key_rows with the very same fits.
  No comparison between signing runs is used.
* Opus H1 supplies S11 trace evidence to W9's interface, with
  W2's selected-field argument. W8 supplies the tail interface.
  The outstanding physical obligations are listed above.
* W2's [key-loss construction](SignLogTopLoss2752.md) supplies D,
  covers, x and onMiss on paper. Use the actual table for the
  canonical completion. Take delivered v = |O_v| on 2…823 and
  zero elsewhere. This gives zero at index 1 on a miss, five at
  leaves and the retained-pair
  lower bound only when both children are full. These are precisely
  the three clauses of Uniform2752TopKey.EmptyRoot. A fallback
  public key proves keygen totality but does not remove this event
  from the joint sign-failure analysis.

### Assembly

Here is the interface from S11 to the probability statement.

1. Supply Keygen.Local at one common budget b with b.bound below
   CYCLE_LIMIT. The tie version obtains this by path_of_tie_log
   and the common-budget equalities. Keygen.total_and_terminates
   gives a generated pk on every hash. A completed key run and
   success of the local top search are different predicates.
2. Split on the result of Top.root Top.scanFull sk at h. On none
   supply the actual TopMiss path. On some p retain the tree and
   mark p at Ready with counters 0,0, and the paid Rows for the
   same tree and mark at every reached payment. At a final successful
   halt use the pack and candidate proof of SignLogS11Fields2752
   (c5796a27a7) with packetKey h p. The typed data, salt field
   and successful verification give Result.of_pack. This proves
   PaidHalt once the trace identifies the winning fields at this
   halt. PaidHalt.finalOutput uses the loaded message at entry.
   The three components now give PairRows. In particular merely
   reaching a successful ECALL cannot replace FinalOutput.
3. Apply CapIssue.issue_key_rows with that split, the local key
   path and fits. Its pair_key identifies the key in the some
   branch, and paid_rows handles the nonfinal retries. This gives
   CapIssue.Statement, with absolute scan fuel 2^25 and 15 slots.
   CapIssue.verified takes the verifier cycle bound from
   Verifier.LayerBudget.limits_proved at the capped companion image
   and 502029 < CYCLE_LIMIT. It gives, at the same h, generated pk
   and any returned signature, verify output isSome. This is the
   precise verify_sign input of completeness_of_lost_key_run.
   This route also avoids identifying the entire signing programs
   of legacy2752 and S. Signer.IssueWire.verify uses just the common
   verification image, sizes and loader.
4. Use KeygenTie.plan.lost as the one common key event. Its footprint
   cover, site draws and onMiss give Plan.lost_bound, weakened by
   key_direct to 2047/2^139. For each message use
   **LogCapTail.cap_tail_le** of SignLogCapTail2752 with the concrete
   visit and stage functions of SignerLog.Scan.TargetStages.
   SignLogCapActiveTail2752 supplies physical_stages. For every
   sk,m,mark use physical_capped_rows on PhysicalRows at every
   covered domain. For each sk,m use physical_cover on BootPaths
   or BootProof.cover_of_top_price on its stated top segment and
   PaidAfterBoot. These give HasCappedRows and CapActualCover.
   The capPlan.lost in the conclusion is definitionally the same
   KeygenTie.plan.lost. The event is no key loss AND sign output
   none, with the same hash in both computations. Its probability
   is at most 2^−395. This is a failure-event cover, distinct from
   coverage of verifier reads.

For a fixed sk outside the union of the key event and these message
events, each sign has some output, and step 3 verifies it with the
same generated pk. Thus everyMessageSucceeds is true by every_true_iff.
The finite union bound is

    2047/2^139 + 2^256 / 2^395 = 2048/2^139 = 2^−128.

Apply Submission.frames_only_budget and completeness_of_lost_key_run.
Equivalently apply images2752_complete_log or images2752_complete_tie
with CapIssue.Statement, the shared verification premise and this
tail, rewriting by sub_eq. The argument is conditional on the named
machine and probability witnesses. The local trace, loss construction and
capped rows and boot paths still require witnesses at this image.

**Why the rows wrapper cannot simply be substituted.** At the W8
pin SignLogCompleteRows2752 calls SignLogMarkTail2752.TargetStages.tail.
Its ActualCover requires gaveUp at 2^25 and **26**. On the capped
program a retry can cross a newly reduced absolute limit, or the
fifteenth retry can stop before the old job stops. The implication
from capped failure to that later job giving up does not follow by
monotonicity. A trace that would succeed on the next uncapped
payment illustrates the missing implication. The capped proof
above uses the moving limits and its own stop event throughout.
LogCap.Components.assembly alone does not yield that probability.

## 2. The exact chronological read lemma

The consumer is `installed_population`’s descent premise through
`descentK_reader`. The message occurrence in terminal history supplies
the signal and the earliest uncached reads locate the local gates
for `StepsOff`. Statistical completeness does not use this lemma.

A successful verifier alone need not have a prior issue in the
public history. Indeed the standalone run on any honestly generated
and accepted input still accepts if one starts a fresh public history
with just that verification. The history is not an input to S.run.
Even on a winning path the frame query can be new. The unconditional
trace assertion is instead that **each occurrence in the actual
verification is represented by a public read**. Here is its proof.

Write A(h,u) = Uniform2752.Asked.calls h u, the ordered list, with
multiplicity. For queries q put R(q) = Event.read q (h q). For any
OracleComp HashSpec computation u and finish function k,

    (Raw.eval h pg sk (hashTree k u)).events
      = map R (A(h,u)) ++
        (Raw.eval h pg sk (k (evalWithAnswerFn h u))).events.

Here events denotes the third projection. Induct using
OracleComp.inductionOn. The pure case contributes the empty list.
In query_bind q next both definitions prepend R(q) and recurse
at next (h q). This strengthens hash_eval's length equality and
requires no cache assumption.

Take a successful finish on some v with signing log l. In
Alias29ColumnContest.checkForgery the continuation after verification
is pure, even though it tests log membership. machinePrograms and
Submission.run postprocess the result by pure maps. By calls_bind
all these maps leave the ordered list unchanged. Consequently the
entire event suffix after the adversary returns is precisely

    map R (A(h, Riscv.execute (S.image .verify) CYCLE_LIMIT
                  (initialState S .verify (v.message,pk,v.signature)))).

Induction on interpreter fuel identifies this list with the actual
valid HASH ECALLs. A valid HASH prepends hashInput and continues
from writeHash with h's answer. An ordinary instruction or charge
adds no query. A halt, invalid instruction or fuel exhaustion ends
the list. Only a successful exit can contribute a true checkForgery.
No counterfactual branch from a static footprint is included.

The padded tree inserts asks only before sign nodes. There is no
sign node in hashTree. Thus the suffix is unchanged. walk_step and honest append one event to the
front of the reverse history on each nonterminal step. Induction
along the tree therefore gives this list in reverse at the front
of the final history. On Keep use the call floors, common generated
key and Draw.keep_terminal to fit the padded path through N = Q−6.
A done step leaves the history unchanged. Under agreement through N
the service has the same history at every one of these indices.

In particular if the suffix length is d and the preceding padded
prefix has length a, occurrence i < d is at public index a+i < N.
For that occurrence take the least j ≤ a+i with the same query.
It exists by the displayed equality. All earlier public events
lack that query, so cached is none at j. At later occurrences
cache_true gives exactly h q. The first j can precede the verifier,
and two occurrences can share it. A prior private signer call is
not such a j because the compiled sign contributes one issue event.
This supplies an actual first-read witness to every gate test.

## 3. From occurrence to record or charge

For accepted bytes use Worker Three's Bytes, RingTrace and UpperTrace
at the unchanged verifier. The first read is msg at the wire salt
and the actual message. It is present even if that pair was asked
earlier. The remaining counts are 544 ring calls, 4+a1+a3 owner
calls, then 445, 408−a1, 445, 407−a3 upper calls and three key calls.
The owner-to-first-draw handoff is counted once. The total is 2257
occurrences, with no assertion of 2257 distinct addresses.

Apply the preceding minimum-index construction on the full padded
history. At j the reader uses its frame selector, a background value,
a prescribed reply with its availability tests, or the current free
word. The classification uses the complete query, including block
count. On the clear, aligned kept path the first two alternatives
agree with the destination outside a genuine hit. For the third
use Place at the nonfree coordinate and the prescribed record. For
the fourth use the exchanged word at that first public read. Equality
of a cached reply to a record is not a reason to classify the first
read as prescribed.

For the *necessary operands* work backwards from the accepted key
using ReaderR9Proof2752 §3. A free stage followed by a prescribed
stage needs the full intermediate named by that stage. It is paid
in L. A fully free ordered terminal hitting the required output is
marked at its first read. The unordered case is in L. On prescribed
stages use the recorded predecessor and full packet. At a double
tip include the second request and its predecessor. At an upper
chain the covered last slot forces a qualifying opening. Follow
the actual selected cut, preserving the earlier endpoint operands.
At the owner and lower calls, a hidden required operand gives the
input test and a free hit gives the output test. Off these events
the selected records give the two row-two zeros and the required
lower cuts. Witnesses obtained at earlier reads remain available
in the final closure by monotonicity. This is the actual-occurrence
stage before quantifying over trial histories in StepsOff.

Thus, under the exclusions in [Installed payment §1](SignLogInstalledGridPayment2752.md),
one obtains the issued-leaf and helper evidence required by the
descent, not an unconditional prior issue of the submitted bytes.
For the same signed message and salt the field comparison gives
the logged bytes, contradicting freshness. Otherwise the actual
frame read just proved and the unsigned opening event give the
core signal. The disjunctions for inactive launches, links and
marks cannot be dropped. None of these public-history arguments
is needed in the union bound of §1.
