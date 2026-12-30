# R9b at one installed verifier execution

Paper proof for the two arguments of gridBounds_of_gates_pop in
[ReaderPopulation2752](../../src/ReaderPopulation2752.lean). Use the
physical inputs of [R9 §§0–3](ReaderR9Proof2752.md), the retained records
of [the selected return](SignLogSelectedWitness2752.md), and the first
read, log and byte lemmas at 23348c9ae1. This gives a specialization
for the installed data. A free ReaderGateOff and abstract Active, Fits,
I,L,η have no such implication. For example taking Keep true, η false,
I,L false, xsA empty and an empty run makes agreement true and gives
no StepsAt by event_nil. Below Keep includes the actual counted win.

## Two conclusions from one execution

Fix ω : {ω // Us ω} and **both** coordinates a,s. In the notation of
gridBounds_of_gates_pop put N = Q−6, sk = key a s, h = gridDest Δω dω
tω xω G ω a s, p = gridService Δω dω ω, t = tω ω, x = xω ω,
pg = machinePrograms SignerLog.sub. Use its actual sign program. When
reusing a legacy verifier lemma transport only the verification program
by verify_same, including its oracle computation. Do not substitute a
different pg in a replay. Write Bad for ∃ j < N, gridIE … ω a s j,
Gen for IGen sk p t x N, Fail for I ω.val a s ∨ L ω.val a s and E for
η ω.val a s. Write Kp for Keep ω.val a s and Agree for the entire
prefix equality through N. These are abbreviations for propositions,
not additional random choices.

Use xs = [] and y = 0 off Kp or on Fail. Otherwise take the actual
forgery v of the successful replay, the decoded d of its bytes, m =
v.message, u the Salt represented by d.fields.salt.val and y =
(h (msg u m)).toFin. Let es be (Run p t x N).1.2, c = replayCore
(config g) r T es emptyCore for the installed game, starts and option
table. Put xs = c.sd. The forgery and d depend only on the real win.
One can equally select them by uniqueness of the replay output and
Decoded.injective. Thus these are functions before the two proofs,
even at points where agreement fails.

Proposed Lean statement in Scan2754P notation (Answer is the digest
answer type). This is a useful smaller interface for the population
theorem. The proof of its sole substantive argument follows below.

```lean
theorem release_pair (Kp Gen Bad Agree Fail E : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer)
    (off : Fail → xs = [])
    (localRun : Kp → ¬ Gen → ¬ Bad → Agree → ¬ Fail → ¬ E →
      Nonempty (StepsAt P xs y) ∧ (event P xs y → E)) :
    (Kp → (0 : ℚ) < 1 → ¬ Gen → ¬ Bad → Agree → ¬ False → ¬ Fail →
      ¬ False → ¬ E → Nonempty (StepsAt P xs y)) ∧
    (Kp → ¬ Gen → ¬ Bad → Agree → event P xs y → E)
```

For the first conclusion take the first projection, dropping positivity
and the two negations of False. For the second, Fail rewrites the event
to event_nil, E finishes immediately, and otherwise apply the second
projection. This expands exactly to so and signal, including the missing
Fail guard on signal. We prove localRun by constructing the following
stronger data before using event.

* StepsAt P c.sd y.
* A read of msg u m in es and T (u,m) = some y.
* For **this v** and every actual log entry at m with chosen salt u,
  its response is some (Wire.pack w) for a w at profileIndex d.digest
  with Verifier.Bind.BoundTo d pk w.

In particular we never need table presence or binding for all accepted
messages at the key. Even a table consisting of one present frame need
not contain a second frame just because a candidate computation accepts
there. The specialization avoids the global hcov_kept and hbind_kept
in signal_of_kept_pad_2752.

## Read witnesses, including the internal calls

Apply under_exact, compile_eq and player_eval_win to the real capped
program and underCap adversary. Keep novel, ver, hiss, hans and hvread
together with v. Use the installed floor, fit and win estimates in
pad_real_done. By Agree at N, es is the reverse of padEvents of this
same compile history. Thus hvread followed by mem_read_padEvents and
List.mem_reverse transfers each verifier read into es. For the message
one can directly use verify2752_reads_msg transported as above. In a
hashTree ending at Raw.done false the pg and sk arguments of Raw.eval
do not matter, by induction on the oracle program. This transports the
legacy message read even though the surrounding compile uses capped sign.

Here is a way to obtain the remaining membership proofs. Use
Uniform2752.Reader.Program.queryList. For arbitrary β the exact bridge is

```lean
theorem read_of_list {β : Type} (b : OracleComp HashSpec β) (q : Query)
    (hq : q ∈ queryList h b) :
    Event.read q (h q) ∈
      (Raw.eval h pg sk (hashTree (fun _ => Raw.done false) b)).2.2
```

Induct by OracleComp.inductionOn. Pure gives empty. For query_bind r f,
split membership in r :: queryList h (f (h r)). The head is the raw
ask, the tail is the induction hypothesis at h r. Mapping output, status
or charge changes no list by queryList_bind and queryList_pure.

Strengthen the **construction** of each passing verifier segment with
this equation, where qs lists its actual calls in execution order,
i counts instructions and the final state is t':

```lean
∀ fuel : Nat, queryList h (Riscv.execute image (fuel+i) s') =
  qs ++ queryList h (Riscv.execute image fuel t')
```

For ordinary Steps use induction on the steps, unfolding one instruction
with positive fuel. Its charge maps over the continuation. For a valid
hash ECALL with x5=0 unfold execute once and queryList_cons. The singleton
is hashInput s', the continuation starts at writeHash s' (h (hashInput s')).
For transitivity split fuel+(i+j) as (fuel+j)+i, substitute twice and
associate append. At the successful halt with positive remaining fuel the
list is empty. Use the same fuel inequalities as the verifier execution
proof. For the last segment it suffices to retain list-prefix inclusion.
Neither the output equality of Decoded.result nor the execute projection
of Unary.Run by itself implies this equation. For example querying and
discarding the answer has the same return value as pure.

Instantiate alongside the passing cases of the execution proof as follows.

1. The salt and digest prefix contributes the one message call. The
   passing gate and unpack are ordinary. RingEntry.query identifies the
   first guard input. Use Unary.Run.steps, hash and trans at their
   construction sites with the equation above. The first serial is
   12+D46. The first projection is 135 exactly when D46=22. Append
   the ordinary calls in decreasing serial order for the rest.
2. In RingSibling.walk the zero case contributes nothing. Trace.more
   prepends the call at tag i w n before the induction hypothesis for n.
   In RingWalk.descend at i+1 append the mate list, the singleton
   request at i and the rowCap i ordinary calls, then recurse at i.
   At zero append only the mate list. The direction swap has no call.
   Append RootWords and each owner merge except the final order-only
   turn. This gives precisely the inputs used by LoadedPath.labels.
3. Unfold candidate, layers, lower and dispatch in the successful
   candidate equation. Each screen is some and every lower report
   produces some pair by inversion of bind. Keep the actual pairs,
   entries and children. At each layer append the draw, the executed
   column suffixes in column order and the tip packet run of
   LayerBudget.node (two calls at 1 and 2). For each suffix append one
   actual call per positive remaining count, keeping the earlier
   endpoints in the folded templates. At each PathFull.climb append the
   first merge and one per successful PathFold turn. Report.finish_iff
   identifies the continuation input. Handoff has no call. At 3 use
   accepts_iff and append the three calls of PathLast.calculated. These
   splits use the matching successful branches of dispatch_run, the
   lower path execution and the top exit. A failed screen or check
   cannot be used because its report has value none.

Induction by append membership now gives the read of **each** named
packet. The same query may occur more than once. first_read_of_history
is applied to its membership in es, never to the position of a call in
the verifier list. Its first uncached read may precede verification.

## Installed history and upper descent

Assume Kp, ¬ Gen, ¬ Bad, Agree, ¬ Fail and ¬ E. If any sign before N is
inactive, take the least such index. Agree there, fits and minimality
feed earliestI_launch and hIL, contradicting ¬ Fail. Every processed
sign therefore has its active physical record by the installed signing
postcondition and the same response by lastWriter. In a suffix of es
only use signs already processed at that time. Induction on the run
identifies them by prepending an issue on a sign, a read on an ask,
and nothing on done. The padded asks contribute no issue.

At each named query obtain i<N, the uncached prehistory es' <:+ es,
and the answer equality from first_read_of_history. Apply
[upper recovery](ReaderUpperRecovery2752.md) at these witnesses. For
clarity the linked two- and three-call tests use the first indices of
the individual packets. Prescribed nonterminal implies prescribed
successor. A mixed path thus has a free to prescribed transition charged
to L. A wholly free inverted path is charged to L by the corresponding
pair case. In a wholly free ordered path the earlier reads are already
in the terminal call's prehistory, firing E. Distinct stages have
distinct headers. This recovers the top operands, token and passing
bare check. At a folded chain use the last covered slot to find a real
opening. Walk backwards in dependency order, using the actual prehistory
at each call. Crossing an unreleased cut would give the input event.
The equal total digit sums upgrade the component inequalities to
equalities. Retain the operands, not only the sums. At positive layers
use the recorded upper judge. At zero the opened leaf identifies the
active place, so use the recorded R draw. The first successful offer
ends its search. Reversing the owner joins now gives both half zeros.

Consequently the actual digest y passes the bare check at a kept place.
The installed table equation at this framed query is decoderP on the
destination answer (free framed cells retain decoderP = none by the
placement law). It therefore gives T (u,m) = some y. This conclusion
uses the active-place proof, not just the fact that msg u m was read.

## One induction for membership and literals

Write τ for the read ticket, k for its tier, aH for the gathered helper
map at c.sd and its place. In Event notation put R = path k τ,
U j = R.site (j+1), V j = Sibling R j. Take A from rowCap below 45,
A 45 = 35, zero afterwards. Set B j = A j except B 45 = 13+(last τ).c.
The following is the proposed purely combinatorial final interface.

```lean
theorem steps_of_tables {H : Type} (k : Fin 3) (aH : H → Ticket) (τ : Ticket)
    (A B : Nat → Nat) (lastB : B 45 = 13 + (last τ).c)
    (mate : ∀ j ≤ 45, ∀ e < cutDeg τ j,
      Mem k aH A j (Sibling (path k τ) j) (e+1))
    (own : ∀ j ≤ 45, ∀ e < B j,
      Mem k aH A j ((path k τ).site (j+1)) (e+1))
    (kids : ∀ j < 45, ∀ b,
      Mem k aH A (j+1) (step ((path k τ).site (j+1)) b) 0) :
    Nonempty (Steps k aH τ)
```

Take Id constantly True **after** filling the three tables. start is
trivial, and each transition pairs True.intro with its table entry.
This removes both trial-history binders and all totalization of verifier
labels outside their ranges. Here is the simultaneous construction of
those tables and the extra literals needed for binding.

For row j use two finite arrays indexed from 0 through cutDeg τ j and
0 through B j respectively. Tabulate backwards from their highest
indices by the actual verifier unary calls above. The highest mate is
F(2+j), the highest active is the projected pair reply for j<45 and
F1 for j=45. Index zero is the resulting endpoint. The invariant on
entry to row j consists of both genuine zeros at U j,V j, completed
tables and mate literal equalities on earlier rows, and the nonce
equality if j>1. The owner gives the base. At either array, induct
upwards from equality at index e to e+1 whenever that index exists.

* At the actual first read a free packet giving this genuine output
  fires the installed output mark E. Thus use localStep_middle for
  unary rows 0,1 and pair row 0, localStep_quarter for pair row 1,
  localStep_deep_unary or localStep_deep_pair elsewhere. Use ¬ Bad at
  that index. The family split follows the decoded site and degree.
* For M distinguish uniqueness of a candidate matching a request from
  distinctness of the examined outputs at one site and degree. The
  latter and the retained selected pointer identify the selected
  examination, including reuse. The former and skip_hit prove that
  candidate has no skipped variable. All required half inputs have
  degrees 1..7, all selected quarter inputs 0..7. These are precisely
  the variables, so each is available. No release of a fixed half zero
  follows or is needed. For Q retain the nonce by pin_alias and
  Ring.unique as well as both available zero operands. For deep calls
  the genuine operand tuple gives equality and absence of the input
  hit gives availability for each required location. At 45 distinguish
  the 135-class output at degree 34 from the input seed at 35. The
  latter is compared as a full operand, forcing its extra bit to zero.
* Convert each available input at its own prehistory to Mem. Induct on
  the installed closure derivation. A grant has its processed ticket
  in the prehistory replay, giving InC.mate or InC.leaf. A join uses
  InC.join with the two induction hypotheses. A downward step decreases
  the outer degree bound in the last constructor. Transport the helper
  witnesses along the suffix by mem_terminal_of_suffix. This populates
  the corresponding table cell while retaining the independent input
  equality.

At the mate cut retain literal equality, including the empty induction
at zero. Below 45 the active endpoint at B j is the pair output. The
same first-read argument at that pair fills kids for both bits and
recovers both ordered zeros. Splitting on the next direction identifies
them with U (j+1),V (j+1), establishing the invariant at the next row.
At 45 retain the guard equality instead. This proves all three tables,
the 46 mate equalities, guard and nonce. Apply steps_of_tables.

## One log occurrence, including the optional response

Suppose IsSignedAt c m u. Rewrite c by replayCore_padEvents_reverse
using frame j = none for the padding query. replayCore_signed_empty
yields an issue m vOpt and chosen = some u. It does **not** assert
vOpt.isSome. Reverse membership, apply hiss and keep this particular
entry. Its issue also occurs after padding, by induction on padEvents
(the sign case retains one issue with the actual answer by hans).
Locate the sign transition that prepended it by the run induction
above. Its physical active postcondition supplies the successful
selected writer. By hans and deterministic evaluation at this sk,h,m
the retained entry is some of that writer's bytes. A repeated equal
entry can use either occurrence with that same response.

For this writer use first-present agreement from R9 §2. Every preceding
absolute index is absent by gate rejection, recorded failure or its
history skip. At the winning index the present value is the actual
answer. The line is injective up to 2^25 since the salt modulus is
2^92. The lookup induction therefore returns this writer's salt.
Comparison with chosen gives u. By the message reply and subtype
extensionality the digest is d.digest. Substitute before comparing
profiles. Retain w and the paths of SignLogSelectedWitness at this
very occurrence.

The common installed top and the same place fix all upper selections
by induction down the path. At a common incoming target the same
ordered examinations up to the first success give the same children
and carry, including on cache hits by the retained pointer. The same
owner and ticket then fix both menu choices and all ring sites.
Earlier opening witnesses used to prove availability may have other
tickets. None supplies a field of w. Use the recovered literals above
for guard, marks 0..45 and ringNonce. Use the recovered upper cuts
at offsets 48,69,91,112 for marks 46..130 and lastTip, and the four
actual tip nonces. For top_op use the actual selected top child, for
leaf_op the four submitted draw entries with their carry bounds, for
path_op the current node at each physical turn with its passed low
check. The matching siblings are the ones this writer divided, in the
reverse store order proved at O5. These and the salt equality give
BoundTo d pk w. Hence bind_decoded identifies v.signature with the
bytes of the retained entry, contradicting novel.

Thus ¬ IsSignedAt c m u. With the actual read, table equation and event
at c.sd,y, apply issueLog_signal_of_history to get Stopped.signal,
a disjunct of E. This finishes localRun and both projections. Abstract
over ω,a,s without changing the installed data or averaging either
coordinate. The remaining Lean work includes carrying the query-list
equation through the passing machine proofs and instantiating the
physical producer, closure and first-read laws. No timing or build
claim is made here.
