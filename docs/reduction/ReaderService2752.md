# The physical service and terminal charge at 2,752 bytes

Paper construction at `3296d667d4` for the reader in
[MachineReader §§3–4](Uniform2754WorkerThreeMachineReader.md).
This gives the safety, timing, suffix replay and reward inputs to the
comparison. The checklist at the end separates local physical rules
from the structural proof. Fix the preparations and selector before
drawing the reader tape d, starts r or options H.

## 1. Two trees and a clock

Use q = Q−2, n = q−4, B = 3115008, f = 2^−128, and the unframed
one-block query j with integer 255. Its low byte excludes the reserved
classes. Use the same background word b there in all services.
Write Rₐ for a asks at j ignoring their replies. Start with

    t₀ = compile pg (underCap adv q) tp pk.

Make t by inserting R_B immediately before every sign, recursively
including in each continuation. Keep original reply types. This t is
the **suffix** tree for the service comparison. Let J translate trees
using [the ticket encoding](Uniform2754WorkerThreeLookup.md#31-an-internal-reply-type).
The priced tree is p = R₄(J t). In particular the decoder acts on the
result of an issue before calling the original continuation. Neither
the player nor the verifier consumes the extra 44 bytes.

For any [permitted lifetime](../../src/Alias29ColumnStopped.lean) L,
[under_safe](../../src/Uniform2754TransportBottomDriverUnderCap.lean)
gives t₀.Safe L. The [Raw.Safe](../../src/Uniform2754TransportBottomDriverLimitedSafe.lean)
recursion gives (Rₐ u).Safe L iff u.Safe L by induction on a, using
any fixed answer for the reverse implication. Now induct on t₀
generalizing L. Done is immediate. At an ask use each child at L.
At a sign exclude zero and use each child at L−1. The insertion lemma
gives t.Safe L. The same induction on t proves (J t).Safe L since
every internal option, even malformed, decodes to some original option
value, possibly none. Thus p.Safe L without a bound on its depth.

The service tape e has length n, with e i = BitVec.ofFin (d (4+i)).
Use this index even after a sign, a repeat or a framed read. We will
compare histories only through n suffix actions. In particular the
service does not have to finish by that time.

## 2. A total channel and its specialization

Use [Channel](../../src/Uniform2754TransportBottomDriverTrace.lean)
with coordinates Empty × Coord, the unique label map and grant false.
On histories shorter than four give b at j and arbitrary fixed defaults
elsewhere. For length h ≥ 4 take the first h−4 entries of the reverse
history, unpacking each issue into its ticket and original option.
This operation is total on arbitrary entries. Use the following rules.

* For a framed read at l use the fixed selector i(l,z) on the supplied
  option z, with a fixed default away from frames.
* For a sign m use the supplied opening as the current ticket. Adjoin
  it to the ticket history for the grant and payload calculation and
  encode that ticket with the resulting option, even on an absent
  response. Use [the ticket releases](Uniform2754WorkerThreeLookup.md#7-the-actual-choice-of-release-sets)
  and [upper qualification](Uniform2754WorkerThreeIssuedLeaves.md#31-which-suffixes-are-open).
  The channel computes the available sets from the annotated history
  and the current ticket, so no state in Empty × Coord needs changing.
* At j return b. On other unframed reads evaluate the prescribed
  partial reply rule on the unpacked history. Use independent background
  for candidate forms as specified by the physical rule. At a missing
  partial reply use BitVec.ofFin (d h) for h < q and zero otherwise.
  Extend the partial rule to malformed histories before this fallback.
  Never consult a test of the current guess against a hidden input to
  select between the two replies.

For [Timed V 0](../../src/Uniform2754TransportBottomDriverLiveTimed.lean)
fix **any** history with length h equal to the index. The first three
channel fields agree as functions on their remaining arguments for
any two tapes. The other field agrees for tapes equal at h, including
on histories with fictitious tickets or a wrong prefix. This proves
timing by function extensionality. Earlier words may influence which
history occurs, but no earlier tape access occurs at a fixed history.

Now fix r,H. Specialize the suffix [schema](../../src/Uniform2752CoupledSchema.lean)
to the physical message answers i(l,H l) and ticket function
O = opening (config g) r H. From any reverse suffix history one can
annotate each issue m with O m. Use these annotations for the same
partial rule and payload, with O m added for the current issue.
Take constant false grants when recomputing all releases. If a panel
stores grants explicitly instead, its required invariant is equality
of the available sets on the compared histories. The construction of
[Lookup §4.1](Uniform2754WorkerThreeLookup.md#41-sessions) gives the
session comparison for such a panel. For the suffix schema, tapeAt
at length i gives e i. The fallback is therefore the reader fallback
at length 4+i. The suffix rule is a function of history, query and
view with O and H fixed. Only the reader channel has to be constructed
before those tables are sampled.

## 3. Synchronization at all suffix indices

Let pack_O replace each issue reply a at m by enc(O m,a), preserving
reads. Let u be four copies of read j b. At the start of each live
suffix step i the invariant is

    suffix tree v, history l of length i
    reader tree J v, history pack_O(l) ++ u of length i+4.

Here the reader is the responding service using H,O. Each prefix read
is unframed and sees b by fallback or cache, proving the base. For the
step, induction on l with [cached](../../src/Uniform2754TransportBottomDriverService.lean)
gives, for every query a,

    cached a (pack_O(l) ++ u)
      = (cached a l).orElse (fun _ => if a = j then some b else none).

Thus cache decisions coincide except possibly at j with no suffix hit.
There the suffix rule itself gives b. A framed ask uses the same option
and selector on a miss. Every other uncached ask uses the matched rule
of §2. Both continuations therefore take the same word and preserve
the history equation. At a sign the encoder stores O m even if the
payload is absent. Its left inverse passes the same option into both
continuations. The grant invariant is updated by adjoining the same
ticket. This proves the step. A done tree stays done on both sides.
Afterwards the [observations](../../src/Uniform2754TransportBottomDriverObserve.lean)
are none. The history length assertion is needed only on live steps.

In particular the four added asks cannot make a free first read into
a repeat since j is outside the free set. They do not change the order
of any linked reads or the release data. At a suffix ask at j the
observer must test the address **before** testing the cache. Erasing
the prefix therefore preserves its charge even when the suffix has
never asked there. To recover original commands erase the inserted
positions by the tree recursion. Erasing by address would remove
player or verifier queries. The invariant applies inside an incomplete
R_B too. There is no assertion that a shorter tape on the original
tree would have given the same answers.

## 4. Policy on arbitrary snapshots

Use the priority list in [MachineReader §4.1](Uniform2754WorkerThreeMachineReader.md#41-choices-and-validity),
with [actionTable2752](../../src/Uniform2752FinalPExtMeterRates.lean).
Here are details that let the same policy work for every price. Take
unit memory and constant next memory. At none take row 11. At present
done, sign and framed ask take row 0. At j take row 6 even on a hit.
At every other repeat take row 0. Use false marks in these cases.

For the remaining asks classify by the full legal packet shape.
Use row 1 for the middle, since [ceiling](../../src/Uniform2754TransportBottomDriverProbe.lean)
equals γ = m/(1−24m). Its fee is already (1+2^−60)γ. For partial
input fees set the fee to zero when inactive, keeping the output
allowance. Decreasing a nonnegative fee to zero preserves both upper
bounds of ActionRate.Valid. First free nonterminal linked reads use
row 11. For ordered free terminals use row 12 or 13 only if the saved
balance is at least one or two respectively. Use row 0 on a failed
guard or unclassified packet. Thus the budget bound k ≤ balance+1
holds everywhere. Validity follows from actionTable2752_valid_all.
The first cases prove both idle fields of
[ExtPolicy](../../src/Uniform2752FinalPExtMeterBaseB.lean).

For totality one may enforce the following extra guard on the mark
predicate A selected at a snapshot. Keep A if

    |{z : Fin (2^256) | A z}| ≤ 2^256 · rate.hit,

and otherwise use false. This finite predicate is independent of the
current word and needs no enumeration in the proof. Expanding
[singleDraw](../../src/Uniform2754TransportBottomDriverLiveResample.lean)
and summing the indicator gives the cardinality divided by 2^256,
proving incidence on **every** snapshot. For a physical target the
guard passes by the local output bounds below. Omitting a mark on a
reachable path without this check would require a new cover proof.

| Test | Bound required on the fraction | Rows |
|---|---:|---|
| One ordinary projection | m | 1, 2 |
| Owner root or join | 2m | 3 |
| Single tip or HT join | 2 rateC | 4 |
| Judge | 128070 / 2^144 | 5 |
| Guard projection | ceil(2^64/135) / 2^185 | 7 |
| Ordinary chain projection | m ≤ rateC | 8, 9, 10 |
| Linked tip | 4 rateC | 12 |
| Key terminal | 5f + 6f² | 13 |

The two ceiling inequalities use ceil(x) ≤ x+1. In row 13,
2^128 ≡ 1 mod 5 gives ratePk3 = 5f(1+f/2)/(1−f), at least the
listed bound. Use [Deep read §4.2](Uniform2754WorkerThreeDeepRead.md#42-output-tests-on-the-same-steps)
and [Issued leaves §4](Uniform2754WorkerThreeIssuedLeaves.md#4-paying-outputs-on-these-same-actions)
for the physical targets. For linked terminals the earlier saved first
reads are distinct and determine unique successors by
[Reader links §3.1](Uniform2754WorkerThreeReaderLinks.md#31-which-actions-count).
After each prefix the balance equals the number saved minus those
consumed by earlier guarded terminals. Each required predecessor is
still unconsumed, proving the guard for the ordered case.

## 5. Actual terminal reward

Let c be [ending](../../src/Uniform2754TransportBottomDriverCapped.lean)
for p at q steps, permitted L, empty history, no grants and emptyCore.
This is the first projection of erun in tables. Put z equal to c with
otherBad cleared. Both [terminal lookup functions](../../src/Uniform2754TransportBottomDriverReadout.lean)
agree at z and c since mst and cache agree and
[IsSignedAt](../../src/Alias29ColumnEagerInv.lean) uses only mst.
Apply [states_from_terminal](../../src/Uniform2754TransportBottomDriverRecoveredStates.lean)
at c using safety and tinv_empty. Thus revisedExt at z gives exactly
the observations in §3, without needing equality of whole terminal
tables outside the reads actually made.

Apply the [stepState recurrence](../../src/Uniform2752FinalPExtMeterBaseB.lean).
The first four choices use k = 1, fee f and no mark, leaving zero
balance. At 4+i the snapshot after removing the prefix is the suffix
snapshot at i with issue annotations. Inducting on i, the memory and
balance are those of the suffix started from zero because the same
rate is chosen, and the marks see (e i).toFin. At a missing observation
k = 0, so the balance increases by one. No live step follows and all
these choices have zero fee and no mark. Consequently, for suffix fee
sum T and indicator η of signal at c or any suffix mark,

    readout g (rewardExt E p d (V d)) c = 4 f + T + η.

The [readout](../../src/Uniform2754TransportBottomDriverVisible.lean)
adds the fee even on a signal. Every suffix ask at j contributes f to
T, including a player ask and any unfinished sign padding. This gives
the source identity for [ReaderTop §2](ReaderTop2752.md#2-exactly-which-two-marginal-checks-suffice).

The local physical inputs are the prescribed reply and release rules,
their specialization to the suffix schema, the target tests above and
the linked predecessor identification. To infer security one still
needs the installed marginal, comparison of real steps with the
service and the unfiltered loss estimates of ReaderTop. No sample is
discarded on the basis of a terminal hit.
