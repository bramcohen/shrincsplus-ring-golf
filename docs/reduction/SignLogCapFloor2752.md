# F on the capped image

Use Images2752 at 336a2b1e8 (the switch to SignerLog.image),
CapIssue at 63a354e81 and the physical cap cuts at 3ab196cc6.
This refines [FirstFill](SignLogFirstFill2752.md) for those interfaces.
The target is

```lean
namespace Alias29.U2752
open ShrincsGolf OracleComp Alias29.Contest

theorem successful_sign_calls (sk : SecretKey) (m : Message) (h : Hash)
    (ok : (evalWithAnswerFn h
      (machinePrograms images2752 .sign (sk, m))).isSome = true) :
    3217187 ≤ calls h (machinePrograms images2752 .sign (sk, m))

end Alias29.U2752
```

Until the shared boot theorem lands, the interface to prove is

```lean
namespace Alias29.U2752
open ShrincsGolf OracleComp Alias29.Contest

def SignFloor.BootGoal : Prop :=
  ∀ (sk : SecretKey) (m : Message) (h : Hash),
    SignerLog.CapIssue.Boot (LogCap.tailEntry sk m) h (fun _ _ => True)

theorem successful_sign_calls_of_boot (boot : SignFloor.BootGoal)
    (sk : SecretKey) (m : Message) (h : Hash)
    (ok : (evalWithAnswerFn h
      (machinePrograms images2752 .sign (sk, m))).isSome = true) :
    3217187 ≤ calls h (machinePrograms images2752 .sign (sk, m))

end Alias29.U2752
```

No keygen premise. All runs below use one fixed answer function h.
Calls means the natural-valued Contest.calls with multiplicities.
The scan proof needs only one successful payment through the first
fixed fill. It needs neither comparison of two models nor the
remaining owner walk. In particular the upper budgets of CapWalk
and the closed case of FixedSegment cannot give this lower bound.

## Exact nonterminal intervals

Use the following predicate in the namespace Alias29.U2752.SignFloor,
with im the capped image. Write X k s for Riscv.execute im k s,
E for its evaluation at h and C for its raw calls.

```lean
def Span (h : Hash) (s t : MachineState) (a : Nat) : Prop :=
  ∃ k, (evalWithAnswerFn h (Riscv.execute SignerLog.image k s)).exit = .unfinished ∧
    (evalWithAnswerFn h (Riscv.execute SignerLog.image k s)).state = t ∧
    a ≤ Alias29.Contest.calls h (Riscv.execute SignerLog.image k s)
```

For any image, when E k s is unfinished, E (k+r) s has the exit
and state of E r (E k s).state, and
C (k+r) s = C k s + C r (E k s).state. The first claim follows
from evaluated_execute_split. For the second induct on k. At zero
the prefix list is empty. At a successor inspect fetch, then the
ordinary result or ECALL mode and validity exactly as in
CapIssue.path_of_success. A fault or halt is incompatible with
unfinished. An ordinary step replaces s by its successor at no
cost. A valid HASH replaces it by writeHash s (h (hashInput s))
and adds one on both sides by calls_bind. Charges preserve state
and exit. This proves the identity even for r = 0.

Thus Span composes by adding k and adding the credits. It has
identity at zero. Steps give credit zero and an Issued.QueryAt
with its actual response gives one. Arrived gives zero by induction
on Issued.Path with reject False. Conversely an unfinished prefix
gives Arrived by the same successor analysis. For a stopped
Prefix with its TracePrefix on this image credit qs.length.
In detail, strengthen CapIssue.stopped by induction on its fuel.
Return a Span to the evaluated selfRunUntil state credited with
the length of Asked.calls of that computation. Stop, missing
fetch, bad ECALL, zero fuel and fault all give identity at the
current state. For ordinary map use calls_bind and calls_pure,
for a valid HASH bind add one and compose the induction result.
Instantiate at n, then use Prefix 0 for the endpoint and
TracePrefix 0 for the list (the two residual runs at zero are
pure). Neither Prefix nor TracePrefix is itself inductive.
There is no deduplication. Drop credit by transitivity of ≤.

If E f s succeeds and Span h s t a has witness k, then k ≤ f.
Otherwise stability from f gives success at k. Splitting at k now
gives success at t with fuel f-k and
a + C (f-k) t ≤ C f s. In particular any such interval pays a.
A successful suffix also gives a path to a successful halt T by
CapIssue.path_of_success, retaining T by induction on the path.
An Issued.Path with reject True and impossible post contradicts
this by Arrived.halt_post. This excludes rejectPath at 0x136c.

## Startup without double counting

Let z be LogCap.tailEntry sk m. Use the S11 startup dichotomy
CapIssue.Boot z h (fun _ _ => True), or just its consequence

```lean
def ToScan (z : MachineState) (h : Hash) : Prop :=
  ∃ tree mark s, SignerLog.CapIssue.Arrived z h s ∧
    LogCap.Ready z tree h mark 0 0 s
```

under success. In Boot the first alternative contradicts success
by CapIssue.miss at 0x1010. For the second use CapIssue.stopped.
This use of Boot requires the startup path for **every** h, including
hashes with a failed top search. A version assuming generation of
some public key is not enough. The physical producer splits at the
return to 0x1010. A zero return already gives the first alternative
by composing enter_quiet with the actual top prefix. On a hit use
the signer's own root pair p. With the hit TopBack, chosenPair,
BootSpan and priced top trace, BootProof.Returned.of_top_back
gives Returned. Returned.boot and BootFrame.front give the first
scan (or use boot_front on its state, counters, bitmap, empty log
and Carry). Use the successful root comparison on **this hit** to
obtain the two quotient bounds. This top-return producer is a
shared startup obligation, not a consequence of the call tally.

For any Arrived z h s with s.pc = 0x1238 its actual interval has
credit 380723. Indeed let k be its unfinished witness. The four
entry instructions of enter_quiet reach Signer.Entry.treeState z
at 0x5808 with x11 zero. The four instructions of top_call_code.call
in SignLogHT3Launch2752 reach v at 0x5e04 with x11 still zero.
Their source PCs are 0x1000 through 0x100c and 0x5808 through
0x5814 in steps of four. Use the actual code at each source.

Put b = 31165283. Apply Counted.treeSeg **.sign** in
Uniform2752KeygenPrefix to v with seed v[24] ++ v[16] and h.
Its PrefixCalls at fuel zero gives 380723 at b on the old image,
regardless of which endpoint witnesses CSeg. Independently
LeafAll.tree at fuel zero gives unfinished at b. To transfer the
count, HT3Builder.within gives HT3Clear.Inside at every old
prefix length less than b. For every j ≤ b the two evaluations
agree by HT3Clear.prefix_eq restricted to j. Counts agree too.
Induct from j to j+1 by the split identity at j, using stability
backwards from unfinished at b. At the common intermediate state
fetch agrees by HT3Clear.fetch_eq, so the one-step counts agree
by unfolding execute. Equality of the evaluated states alone
would not give equality of counts.

Consequently k ≥ 8+b. Otherwise its endpoint is either one of
the eight source PCs above or in [0x5808,0x621c), by splitting
after eight steps and using Within at k-8. Both contradict the
scan PC. Splitting k at 8+b therefore pays 380723 before s.
This argument avoids matching the endpoint selected by CSeg
to a boot witness and never charges a startup bind twice.

## A physical lower return with a counted beginning

Use the following projection of SignLogLowerReturnLoop2752 in
LogHeap.Logical.Traverse. Bind l, I, h, H and s as there.

```lean
theorem physicalFinish (p : Place) (at0 : AtSeek l I H s)
    (cs : Caller l I s) (shape : Shape l H none) (one : H.active = 1)
    (links : Links l H) :
    ∃ tag qs t, FinishRun l I h H s tag qs t
```

Induct on slots s. Apply commonSeek with L₀, books_true and
the given Shape, root index and Links. Realize that seek on s
with cs and the trivial invariant. Let G be the final heap and r
the resulting SearchSpan. If G.active ≠ 1, r.fail with the
search cost finishes with none. Otherwise r.hit and rootAction
give a callback act to u,v. Apply pairedTurn p to the **same**
hit and act twice, with the final links and Side.refl. Its
second projection's first field is Response at turn G v.
For done tag this is FinishAt, so use r.finish. For more it is
Again, so r.repeatAt gives the new seek and caller, hit.shape,
the same active index and links, and a strict decrease by
smaller. Recurse there and use append. This is precisely the
physical part of together. Ignoring the unused model and query
permission outputs eliminates OffersAt and the tree-number
hypothesis. The frame, true instruction prefix and result remain.

For any actual Request LogCap.extra old decoded p n k l s and
Tables s, obtain a t satisfying

```lean
Span h s t (LowerLeaf.All.blocks l) ∧
  Report LogCap.extra p l s t ∧ LogCap.Tables t
```

Apply A5.buildOne at req.pc, req.base and req.link. For its endpoint
v set I.triple f k = v.getMem (source f k) and I.tree = s.getReg .x11.
Shared holds by Builder.tree, reflexivity and A5.flags on the
returned Leaf.Built. Builder.path and Builder.length supply the
entire credited interval. Builder.setupSeek with the tables and
SeekEntry.caller with req.pad give the setup trace and caller.
Apply physicalFinish at H₀ with shape_zero and links_zero. Append
the setup and finish prefixes at zero credit. Compose the two
Preserved frames. Transfer counts with frame.counts and project
the report as in matchModels using extra_safe. For none use the
zero tag. For some G, Won.shared with itself at p gives Picked,
and preservation of the cursor gives the other selected field.
Neither case needs bounds on marks or nonce values.

## The last payment before a full fill

For a live scan the following target suffices, uniformly in the
actual history. Use z = tailEntry sk m and let fuel vary freely.

```lean
theorem scan_floor (d : LogCap.ScanAt (LogCap.tailEntry sk m) tree h mark fs i j s)
    (ok : (evalWithAnswerFn h (Riscv.execute SignerLog.image fuel s)).exit = .success) :
    2838648 ≤ Alias29.Contest.calls h (Riscv.execute SignerLog.image fuel s)
```

Induct on N-i. The invariant d.live says j < 15 and i + 2^21 j < N,
with N = 2^25. Use LogCap.call d, the actual reply and CapIssue.dispatch
to reach u. Drop even the salt query's credit. Peeling gives
success at u. In the direct reentry case use induction at i+1,j.
In the closed case use rejectPath. In the payment case keep p,
the selection and Paying. Split classically on

```lean
SignerLog.CapIssue.Reaches u h
  (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1))
```

A witness gives an Arrived prefix from u and hence success at its
endpoint. The closed disjunct rejects, the other disjunct supplies
the actual updated history for induction at i+1,j+1. No first-cut
or cost argument is needed. Even if this witness goes through
several expensive phases we may discard all their credits.
Both recursive calls strictly decrease by d.live.

In the negative case follow CapIssue.launch_peel, retaining the
two Steps proofs from d.attached and ht3_run. The former starts
at u. The latter ends at the HT2 Request given by d.initial_request,
with Tables by ht2_counts_word. Use exactly n = N-(i+1),
k = 26-(j+1) in the saved Request. The 26 belongs to that
interface, while 15 belongs to Active.

For each layer start with Arrived u h s' and its actual Request
and tables. Append the physical return above. The zero tag
contradicts the negative case by lower_back and Back.zero_reaches
at LogCap.installed, composing Arrived from u through the return.
The one tag yields PathWindow.report with a Steps proof, Handoff
and Following. Transfer Tables with carry_handoff. No other tag
is produced by FinishAt. If using a general Report instead, tag
four is eliminated by four_path and success at the return, as
in CapIssue.layer_ok. Following reduces in order to the HT1
request, the HT0 request, then the Ring. Carry both the zero-cost
reachability witness and the growing Span at every endpoint.
This keeps all three builds on one path without a global
AfterBuilder assumption.

| Interval | Count |
|---|---:|
| HT2 | 43 + 512 (1 + 21 · 53) = 570411 |
| HT1 | 83 + 992 (1 + 22 · 42) = 917683 |
| HT0 | 43 + 512 (1 + 21 · 53) = 570411 |
| Ring up to pc 218 | at least 780143 |

The first three numbers are closed reductions of LowerLeaf.All.blocks.
The last interval is proved next. Thus even the negative case pays
2838648 before any later attempt. This completes the induction.

## Count the fixed rows before the owner walk

Use SignLogRingClear2752.to_clear only through its descend cut.
The additional invariant on the physical steps in SignLogRingCalls,
RingChain, RingLaunch, RingColumns and RingRows is Span h s t b
for the displayed block index b. It must be carried when constructing
the witness. The type RowWindow.Charge alone has no such field.
An implementation can use a parallel version of these lemmas with
Span in place of Charge and drop the ordinary budget parameter.

* Every short ordinary fragment transfers by RowWindow.short_run,
  hence contributes zero. At the HASH inside seed_exact, pair_exact
  and link_exact transfer the ECALL by Direct.fetched with
  RowWindow.verified and the given window membership. Port.mode,
  input, len and output prove valid HASH. Credit one with the same
  answer h and retain the old state facts. Thus all three calls
  contribute exactly one each when taken.
* At pc 193 keep the counter equation x4 = base,
  x28 = base + 256 n and base + 256 n < 2^64 from chain.
  The path, guard and comparison are ordinary. Zero exits to
  pc 203. A successor executes one link at pc 168, reduces x28
  by 256 without wrap and recurses with the preserved slot and
  port. This pays n, including when the guard stores a path word.
* In body at pc 91 take exactly one seed or pair call according
  to Site.choice, then the above chain. The commit is ordinary.
  Column i thus pays 1+n. Induct with i+k = width d j to pay
  k (1+n), retaining Site and Frame on the same endpoint. With
  row setup and exit this gives width d j times (1+degree s j).
  Induct on k in descend from Start d (k+1), transferring the
  remaining degrees with Frame.blocks_eq. The base is identity
  and the endpoint is pc 218 of the row code. This yields

```lean
theorem counted_descend (h : Hash) (k : Nat) (hk : k ≤ 44)
    (r : Start d (k+1) s)
    (hp : s.pc = if 2 ≤ k+1 then pc 63 else pc 218) :
    ∃ t, Span h s t (blocks s d k) ∧
      t.pc = pc 218 ∧ Start d 1 t ∧ Frame s t
```

From Ring at 0x69cc take metadata_run at zero credit and use
LogCharge.initial with the actual height and stack. Apply the
last lemma with k = 44. LogCharge.blocks_price uses the metadata
and ring.parameters.caps to replace blocks by price d 44.
The height is 4, 5 or 6. RingRows.prices and exactCosts give
780143, 793974 or 807293 respectively. No row-copy, menu or
owner search requests need be counted. The later cap-walk
budgets can be discarded because a successful run cannot stop
within any unfinished interval established here.

## Assembly

Unfold machinePrograms at sign, erase the pure output map with
calls_map, and project the success guard onto execute at CYCLE_LIMIT
as in SignCallFloor §5. On the switched submission its initial
state is z and its image is SignerLog.image. Apply ToScan, count
its interval by the startup argument, and peel that interval.
Run scan_floor at the remaining fuel. Addition gives
380723 + 2838648 = 3219371 ≥ 3217187. All inequalities apply
to each execution independently, including repeated messages
and identical queries.

The exact external startup interface still to be supplied to this
assembly is the implication from successful execute to ToScan
above (Boot suffices). The rest of the decomposition uses the
local physical lemmas listed here. It does not assume an issuance
or verification theorem.

## Connecting the two shared startup suppliers

The following adapter keeps the two interfaces used in TopAssembly2752
and SignLogCapIssueKey2752. It introduces no independent boot work for
F. In Alias29.U2752.SignFloor use the exact expansion of CapIssue.TopMiss
to keep the verifier and keygen modules out of the prerequisites.

```lean
theorem bootOfTop
    (found : ∀ (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node),
      evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      ∃ tree, LogCap.BootProof.Returned sk m h p tree)
    (noneFound : ∀ (sk : SecretKey) (m : Message) (h : Hash),
      evalWithAnswerFn h (Top.root Top.scanFull sk) = none →
      ∃ t, SignerLog.CapIssue.Arrived (LogCap.tailEntry sk m) h t ∧
        t.pc = 0x1010 ∧ t.getReg .x10 = 0) :
    BootGoal
```

Fix sk, m, h and split on the option result at this h. The miss
supplier is exactly the left disjunct. On a pair p obtain the tree
from found, then use Returned.boot for the BootFrame at bothRun,
its step limit and BootSpan. Take the decisions in BootFrame.front
up to the call to indexed_start. Explicitly, boot_before_scan
identifies the bootRun endpoint with the first component of bothRun.
Transfer BootFrame and the pad words along this equality. The two
root_small bounds give Top.quotient_lt for the token fields of
Carry. The bitmap and empty log give Both for the empty history.
Apply boot_front with these facts and the same 33-step allowance.
Its first conjunct is Ready at evalWithAnswerFn h (startup sk m).
Expanding the final pure projection of startup gives exactly the
state in Boot's right disjunct. Use the same tree, mark p and True.
This avoids extracting an endpoint from an arbitrary ExitLink.
