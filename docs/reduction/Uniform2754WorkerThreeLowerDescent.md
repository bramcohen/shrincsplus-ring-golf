# Back from an identified HT0 draw to the lower marks

Unrefereed paper argument at
`91188e48cc1f0f0585a26cd6e181af4019b09f77` for the
2,752-byte candidate. Use [Bytes](Uniform2754WorkerThreeBytes.md),
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md),
[Selection](Uniform2754WorkerThreeSelection.md),
[Lower inputs](Uniform2754WorkerThreeLowerInputs.md) and
[Opening grant](Uniform2754WorkerThreeOpeningGrant.md).
We use the last note at `Π=point2752`, with `K=5713` and
token radix 75723.

## 1. Statement

Consider a successful verifier trace at place p with accepted
digest g and `read g=(p,t)`. Assume that its actual HT0 draw
**packet** is the selected owner offer packet at this place.
The upper part of the proof has to establish this, for example
by [Upper cuts](Uniform2754WorkerThreeUpperCuts.md) §5 and its
hypotheses. Knowing only the draw's rank and carry is insufficient.

Take the fixed successful owner computation of Lower inputs §§3–5
at p, including all its examined entries, with the selected
positions, indices and values it specifies. A lower reference for
the submitted t is obtained by taking t's actual owner, turns and
cuts in this fixed computation. Thus it can be defined even for
a ticket that was never issued. Require this same reference
on all occurrences to which a comparison below is applied.
This includes any earlier occurrence used through a cache.

Use the actual processed prefix of Opening grant §2, through
the verification reads. For a public read at time i let Cᵢ
be its §3 closure on present helpers at p immediately **before**
that read. Include a helper as soon as its sign lookup has
been processed. Let C* be the closure at the end. Use the same
time convention for the local visible set. Assume this set is
contained in the projection of Cᵢ in Opening grant §5.
Equality there is sufficient. The local menu and first-read
premises in §§3–4 below describe the comparison needed on this
path. They include the identification of the physical reference
with the selected menu on the used sites. Assume that the
public history, including verification, fits the tape of N
words. Section 1.2 proves this on the stated counted path
and gives a version with an explicit late-use event.

**Conclusion.** Subject to these premises one of the following
holds.

* There is a first public read with one of the explicitly
  specified output or unavailable-input events below, including
  the existing middle-row mark, or there is a stated failure
  of reply agreement.
* All 47 lower fields and the nonce agree with the reference.
  All `d` owner siblings agree with the selected path, including
  their quotients on the wire. Moreover
  `Scan2754P.event Π b.sd g` holds for the terminal core b.

The first alternative specifies what still needs exclusion or
a probability bound. We detail which part already follows
from the local service and its `alive` flag. The conclusion
requires neither injectivity of the random function on an
entire address class nor the existence of an issued signature
with ticket t.

### 1.1 First reads

Use one chronological history of the public interface, including
all the verification reads. For a request q use its **first**
occurrence there, even when the occurrence used in the proof
is in the verifier and the earlier one was a player request.
For the actual function the reply repeats. For the service use
[`cached` and `Service.next`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverService.lean#L23-L50).
The first occurrence inserts its reply. Reading a different
request or issuing a signature leaves lookup of q alone, and
a repeat inserts the same reply. Induction therefore gives the
same result at every later occurrence. See also
[`first_answer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverFirst.lean#L37-L74).
Assume synchronization of the histories and equality for the
responses being transported, or record the first disagreement.
Internal reads made by the signer are part of the computation
defining the reference. They do not by themselves put q in
this public cache.

When an argument below gives an operand in Cᵢ, use `Cᵢ⊆C*`.
When a later backwards step concerns a different call, return
to that call's own first time. In particular a mark can have
been delivered after its first public use and still before the
final verification. Testing the input only in C* would miss
this possibility.

### 1.2 Time on the full public history

Number events starting from zero. Let E be the number of
public events in §1.1. Each ask counts once, including a
repeat, and each processed signing request counts once,
including failure. Include the whole verifier suffix.
Use N for the length of the tape in §3. **Require `E≤N`.**
A first read at i has `i<E≤N`, so is an index of this tape.
This includes signing requests as well as all reads.

Here is a sufficient condition for that hypothesis on the
physical path. Use the same hash H, programs, sk, public key,
player and fixed coins throughout. Suppose keygen returns
that key, costs at least three, and every signing program
on this H and sk costs at least one, in the call meter.
For sufficient physical inputs see [Machine](Uniform2754WorkerThreeMachine.md)
§3 on this same H. There `KeyEvidence` supplies the floor.
On the rows under consideration the head, body and strict
room premises for the signer give a first message read
for every m, even on failure. That argument uses the
candidate's positive signer fuel `2^25`, distinct from the
public tape length N here. Neither lower bound is inferred
from the event list.
Suppose the counted result is true with charge at most Q.
Then `Q≥3`. Take `N=Q−2` and
[`Common.tree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L33-L40)
to be the corresponding compilation. By
[`compile_eq`, `count_steps` and `paid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverExact.lean#L35-L74)
the count in the win is the sum of the keygen charge
and the nonnegative `Raw.eval` charge. In particular

    3 ≤ keygen charge ≤ keygen charge + Raw.eval charge ≤ Q.

The last inequality is the budget component of the win.
This derives the Q premise directly. The length of the
`Raw.eval` event list satisfies

    E ≤ Q−3 = N−1.

In detail, `Raw.eval` lists one event per ask and issue
in execution order. On a sign its meter adds the cost of
the sign program. On a read it adds one. Thus by induction
the non-key charge dominates length. The
[compilation of `finish`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRaw.lean#L28-L65)
includes `checkForgery` in that same list. No terminal
query has to be added to E. By
[`terminal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTerminal.lean#L42-L54)
the honest walk at N has stopped with the reverse of just
that list. In particular there is no off-by-one issue at
the last verifier call.

If the service uses the restricted player, first apply
[`under_exact`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverUnderExact.lean#L15-L38)
to the counted win, then apply `paid` and `terminal` to
the **restricted** compilation. In `under_exact`,
[`within`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverCut.lean#L15-L22)
gives the lifetime condition and
[`replay_length`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverUnderCap.lean#L37-L58)
bounds the log length by the non-key charge up to the
end of play. A log-length bound alone would omit reads.
There is no inference of equality of histories just from
equality of two metered results. Use the trace of the
compilation that is being compared.

For a shorter tape one can instead add a late first use
to the first alternative of §1. It suffices to flag a
first occurrence at `i≥N` of any call for which (1) or
the resolver rule is used, before applying either.
In [`portion` and `joined`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L54-L79)
the private read then returns none and the panel uses
the fallback. Agreement with H alone in this case
would give no resolver conclusion about inputs. We
assign no tape bound to this additional event.

### 1.3 Transferring the time bound

Here is a pointwise version of the common-path hypothesis
that is sufficient on the counted run. Write dTape for
the tape and use the panel, U and c of §3. Require the
same initial raw tree. Assume `Coupled`, `MenuConsistent`
and `quiet` as specified in §3.3. On every matching
prefix before E require the following two implications.

* At a fresh ask q outside `inside`, the fallback read
  on the common reverse history is H q.
* At a sign m, the sign field of `response c ss U dTape`
  on that history is the actual option returned by the
  sign program. Compare the entire option, including
  the bytes of a present response.

Then the [snapshot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePrefix.lean#L33-L61)
after j events agrees with the honest command and reverse
history for every `j≤E`. Prove this by induction. Initially
both use the same tree and empty history. For `j<E`
the honest command is active, since the evaluation has
another event. By §1.2, `j<N`. On a first ask the cache
is empty. Apply
[`Services.reads`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L103-L126)
at `⟨j,j<N⟩` with the first implication. The response
equals H q. On a repeated ask use §1.1 and the common
history, which already contains the honest response.
On a sign apply the second implication. In all cases
[`Service.next` and `honest`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverService.lean#L39-L70)
use the same continuation and prepend the same event.
This proves the induction. At E the command is done,
and additional steps to N leave both histories alone.

This argument starts from a bound on the honest list.
It does not assume the service has the same length
before proving agreement. It addresses the outer command
and history. The opening-core labels used to construct
the grants and the fallback and signing premises still
have to be supplied on the actual path. The lower bounds
on keygen and signing calls in §1.2 are also physical
premises here. The induction uses **U** in the panel at
each step. For a comparison after moving the table, one
must prove the two implications and the service hypotheses
for that comparison, or prove that the relevant commands,
grants and replies there agree with these. No change of
table follows from the length bound.

## 2. Down the selected owner tree

The endpoints of an owner-root call are full 129-bit labels.
The output used by its parent is the projected node

```
M(a) = (a mod 2^120) + ((a / 2^128 mod 2^64) mod 131) · 2^120.
```

The internal owner merges use the same output rule. For each
nonroot tree site take the examined packets completing entries
at this site in the successful calculation. Include earlier
discards as in Selection §1. Fix the two-word output of the
selected entry as target, once per site. This fixes a target
at every owner, with no choice depending on the submitted path.

At a first read of such a packet use the examined answer
there, or record disagreement. At a first read of any other
packet of the same type and site, record an output event if
its M equals the target. Then off these events a matching
reply proves equality of the whole request to the selected
one. Indeed the packet belongs to the examined set, and
the entry it completed has the selected output. By Selection
§6 it is the selected entry. A child used in several pending
pairs still has one such entry. The uniqueness assertion
is local to that site in the successful prefix.

Apply this implication to the actual trace. Equality of the
HT0 draw packets fixes the final ordered pair by (4) of Ring
and owner trace. The top bit of `o` gives the active side.
For heights `d−2,…,0`, the active output is now known, so
the preceding implication identifies the generating parent
packet. Read its children by (3) there. The next bit of o
fixes their order relative to the path. This fixes d opposite
nodes in all. At each slot the current and opposite nodes
determine its quotient by Bytes §4.1. The bottom active
output is M of the owner root. Use the implication at this
owner and then [`Root.unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754CallsAddress.lean#L74-L97)
to obtain both full half endpoints **in order**. This last
use is on equality of packets. Merely inverting M would not
recover these endpoints.

## 3. What the local service already gives

Use a snapshot of
[`response c ss U dTape`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePrefix.lean#L32-L36)
at each public time i below N, the length of dTape. The
table U here is the **source** table of this panel. In an
application to a moved table, the common path and any
identifications with the moved replies must be proved on
the actual comparison. Table equality everywhere is unnecessary.

At the packed 40-bit place p assume an
[actual outcome of `core`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L41-L60)
at the specified fuel on U. Use the resulting menu a, setup u,
local service s, and `w=physicalLayout` at this width and place,
as in [the active row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L43-L66).
Assume the fixed owner indices, examined menu and selected
values agree with this a. The two tables of degrees 0 to 7
at rows 0 and 1 satisfy
[`FromTable`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteAnswers.lean#L18-L41) on U. For the actual
core just specified the two equations hold by definition as
in [the construction of ht](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L60-L70).
For agreement with the physical signing computation also
require its row-two bases at the selected sites, table
agreement on the relevant requests and equality of the
examined and selected index records. Lower inputs §§3 and 6
describe those requests and the full-reader alternative.
Put `X=original (w.build a u)` and
`rᵢ=publicSet s.grant esᵢ` for the reverse history before
the read. By [`public_forward`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L48-L62)
this is forward.

### 3.1 An address exists without knowing the submitted operands

At owner o denote the two sides by α,β. The three
[site indices](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteWire.lean#L18-L39) in
[the physical layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverLaw.lean#L12-L16)
are `hi=2o+α`, `hu=hi` widened to 256, and
`qi=4o+2α+β`. There is no wrap at these rows. Use
[the output constructors and their reads](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteWire.lean#L64-L74).

| Actual verifier request | Output at this site | Input fields of interest |
|---|---|---|
| Quarter unary at e below 7 | `.q o α β e i` | Degree e+1 in the same quarter |
| Half unary at e below 7 | `.h o α e j` | Degree e+1 in the same half |
| Half pair at 7 | `.pair o α j` | The two quarter zeros |
| Quarter pair at 7 | `.nonce o α β i` | Nonce and the ordered row-two endpoints |

Here i and j stand for menu indices, distinct from the
public time. In the first three rows of this table the
corresponding output satisfies [`middle`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRecognize.lean#L33-L36).
The fourth is treated in §4.

For **each** row the actual query q satisfies
[`addresses (addr q) O`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L64-L70)
for the named output O with its selected index. Here
[`addr`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverService.lean#L26-L34) is the actual packet
integer since these are one-block calls. To prove this
take [`packet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportWire.lean#L22-L39) with a
suitable base and operand function. Every submitted operand
at these sites is below `131·2^121`. For the two literal
marks use the radices of Bytes. For completed chains and
the pair and unary replies use their retained label. The
row-two endpoints have that same bound. Thus split an operand
by remainder and quotient at `2^121` to obtain an element
of `Menu.Label`. Its [`encode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportWire.lean#L7-L15)
is the original integer.

For a unary, set the corresponding step field to this label
at the required index. For a half pair set the **two fields**
indexed by false and true, so there is no conflict even
for equal menu indices. For a quarter pair set the two
base values at the site separately, and use the submitted
nonce, which is below five. Extend the functions arbitrarily
elsewhere. By [the three packet clauses](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754CallsAddress.lean#L102-L113)
this realizes the query. In
[`place`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L10-L20) the operands are erased
and even the quarter nonce is replaced by zero. Therefore
the required places agree. This existential representation
does **not** assert that the actual operands were genuine.

### 3.2 A first-time consequence of the global mark

By [`target_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L72-L79) the target is
`some (saved a (pin a O))`. Write Z for that saved label.
It is the selected output at the site and degree. The
same target is used by the global check. Here is the
location argument, including for a quarter pair.

Here is the required address statement on paper. Take
`w=physicalLayout m p`. For every output O and every
query q,

    w.addresses (addr q) O  ⇒  locus (addr q) = widen p
                               and locate q = p.

Indeed after applying
[`same_place`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L64-L70)
the left side of the first equality reduces by the
[definition of `locus`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterPositionOwner.lean#L31-L34)
to `site (place (w.read O))`. In [constructor order](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteWire.lean#L64-L74) this is
the position of a quarter pair, quarter unary, half unary
or half pair respectively. Each is the position of its owner, namely
`widen p`. Now
[`locate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L43-L50)
takes that value modulo `2^40`, which is p since p is
already in range. This proves both conclusions directly.
The existing [`owning`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceLocal.lean#L43-L48)
and `located` lemmas have a stronger hypothesis,
`selectedRegion`. Their statements cannot be applied
to a quarter pair. The displayed argument uses the
address witness alone, including for `.nonce`.
Now [`found`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePeek.lean#L74-L87) at this
outcome makes `atQuery c ss U q = some Z`.

At the first occurrence i of q, `i<N` by §1.2 and the
cache is empty there,
so [`nextLabel`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L34-L45) is also
`some Z`. Consequently

```
Menu.label (dTape i) = Z    ⇒    mark c ss U dTape i.           (1)
```

In particular `alive c ss U dTape N = 1` excludes the left
side. This is about the indicated word of the tape. A
callback returning a different word needs an argument about
that word. The distinction matters for the quarter pair.

### 3.3 Recovering a middle call and its available inputs

At the first public read of a middle call with selected
retained output, suppose (1) does not strike. By §3.1 the
query belongs to [`selectedRegion`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverVacant.lean#L15-L18).
By [`current`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTape.lean#L20-L33), `esᵢ.length=i` since
the command is an ask. Thus the panel read is in range.
By [`recorded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L56-L70) and the
[definition of the row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L54-L79)
the reply of the service is exactly

```
resolver w a u (physicalDraw w a u U)
  (PublicRun.visible X rᵢ) q (BitVec.ofFin (dTape i)).
```

The location proof used p, and at a read the local view
has no proposed sign. These are also the reductions in
[`on_menu`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L43-L65) before
the comparison of answers. By the common-path hypothesis
this is the actual reply at the occurrence being used.

Equivalently the [`local_reply`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceLocal.lean#L54-L64)
calculation gives the same resolver for the installed
taped service under `esᵢ.length<N`. Use
[`joined_read`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L80-L102)
with the included row to return to the panel. On a
matching reverse history the honest installed set is
`publicSet` by [`accessible`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverClosure.lean#L64-L99).
On the local machine use
[`released`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRetained.lean#L40-L63).
By Opening grant §5.1 this set is exactly the projection
of Cᵢ if the stipulated grants are supplied. This is
where the release premise in §1 enters.

Here is a sufficient condition for that agreement at a
first read on the common path. Let the physical function
be H. Use the `Coupled` relation of §5.1 and assume
`MenuConsistent c ss H V` and `quiet c ss U dTape B`
at the table B used for loss. By
[`quiet_row`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L103-L114)
the actual row at p on U has fewer than one guess.
Apply
[`on_menu`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L35-L86)
with that row, §3.1, the synchronized snapshot and empty
cache. It gives the required equality to H q. For a read
outside every actual selected region the corresponding
premise is precisely equality of the fallback read to H q,
as in [`fallback_read` and `reads`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L91-L126).
Only the first of these arguments is needed for §3.3.
This is a way to discharge a read premise, leaving the
synchronization of earlier sign replies to be shown.

[`Retained`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverResolver.lean#L42-L46) holds by direct
substitution of [`physicalDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRetained.lean#L19-L20).
The reply hypothesis and §3.2 give `protectedHit` on the
resolver's output. Apply [`output_step`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOutput.lean#L38-L70)
with these data, `FromTable` and `Forward rᵢ`. Its first
alternative is precisely the excluded tape equality in (1).
The other gives an output O' with `pin a O'=O'` and
`Recognized`. By [`recognized_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverRecognize.lean#L59-L69)
we have all four statements

```
examined a O'                  middle O'
w.firstMissing a u rᵢ (w.read O') = none
(w.build a u).keys X (w.read O') = addr q.                       (2)
```

The last equality gives a second address witness at O'.
Apply `same_place` twice and
[`pin_unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L30-L42) to see that
`O'=pin a O`. Thus the recognized index is the selected
index. This uses the local no-alias argument inside
`output_step`, including examined indices other than the
winner. It never uses uniqueness among unexamined replies.

To read (2) in physical terms, the three identities
[`q_input`, `h_input` and `c_input`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteRead.lean#L29-L49)
substitute the next-quarter degree, the next-half degree or
the two quarter zeros. Apply [`initial_q` and `initial_h`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteAnswers.lean#L60-L76)
at the examined indices. For the pair the two component
indices are examined by
[`quarter_mem`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSite.lean#L35-L45).
This gives exactly the genuine operands in their original
order. Use the actual packet equality and
[`Ring.unique`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754CallsAddress.lean#L38-L56)
to recover them from q, including bit 128.

For the release assertion unfold
[`firstMissing`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverMissing.lean#L24-L37)
using [the fields and sources](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteWire.lean#L90-L109).
Then [`quarter_ready` and `half_ready`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverReady.lean#L22-L42)
give the following entries of rᵢ.

| Actual call | Entries equal to true |
|---|---|
| Quarter unary at e | `(o,.inl (α,β,e+1))` |
| Half unary at e | `(o,.inr (α,e))` |
| Half pair at 7 | `(o,.inl (α,false,0))` and `(o,.inl (α,true,0))` |

In the last line the option `or` returning none implies both
options are none. For the unary cases use that the selected
slot belongs to its examined set, as in the two readiness
proofs. In particular e=0 on the **half** uses the first
half entry, representing degree one. The output at degree
zero of the half is fixed outside `Coord`. One cannot apply
[`clear_inputs`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverReady.lean#L44-L73) to it as though it
were a chosen coordinate. The direct application of
`half_ready` above covers it. By the assumed release bound
all these operands belong to Cᵢ at their physical locations.

## 4. The quarter pair and the two owner rows

### 4.1 The nonce is a boundary case

A quarter pair cannot be a middle call. Any representation
of this same address by a menu output has quarter place, by
`same_place`. Thus [`outside`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceLocal.lean#L34-L42)
makes the middle resolver return its other argument, and
`selectedRegion` does not force the panel to use a tape
word. Also [`classify`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverParse.lean#L56-L67) on the
quarter form gives none. We use explicit tests for this case.

At this site let B be the set of whole packets at **examined**
nonces with the genuine ordered row-two inputs. It includes
the selected packet by
[`pin_examined`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L22-L29).
At the first public read of a quarter pair do the following.

1. For a packet in B use its saved answer at least at the
   level of `Menu.label`, or record disagreement. If either
   of its two row-two inputs is absent from Cᵢ, record the
   unavailable-input event. A sufficient single test compares
   the operand at the first missing side, left before right,
   to the true endpoint there. This side depends just on the
   site and the prefix releases, and the test succeeds on a
   genuine packet with a missing operand.
2. On any packet outside B, record equality of the returned
   label to the target Z. For the panel in §3 this is
   a test of the fallback, as shown in §4.1.1.

Off these alternatives a selected retained output forces
membership in B with both inputs already available. If the
examined index is j, the corresponding output
`O'=.nonce o α β j` has `saved a O'=Z`. Its pin is the same
as that of O in §3.1. Thus the nonce case of
[`pin_alias`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverTarget.lean#L44-L62)
gives the selected index. It uses no-alias at degree seven
for the examined set. This invocation relies on the
[accepted menu and its scan](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSite.lean#L19-L45)
in §3. Membership in B gives actual packet equality, so
`Ring.unique` gives the nonce and the two ordered operands.
This last step needs the full packet. In particular
[`form`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteRead.lean#L11-L15) of a quarter keeps the nonce
but does not store the base operands.

#### 4.1.1 Which answer the panel uses

For the present panel the second test above is a separate
obligation. This remains true when the target is exactly
the one in (1). Here is a precise statement on the fair tape
in §6.

Fix c, ss and U, an index i and every tape coordinate other
than i. Suppose a first ask at i is a quarter pair outside
the fixed set B, with the actual outcome and target Z of
§3.2. Write q for this query and `d[z]` for the tape with
word i set to z.
By [`unaffected`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePrefix.lean#L63-L82)
the ask, the history es and its empty cache entry are the
same for every z. There is no `inside` witness. In fact for
**any** width and position the middle witness would have
to give this same quarter place, impossible by §4.1.
Consequently [`fallback_read`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L91-L102)
gives

    (response c ss U d[z]).read es q = c.fallback.read es q

for every z. This uses the fixed [`Common`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L33-L40),
including its fallback function. The right side has no
remaining tape argument. The target and B likewise use
the fixed menu and ordered row-two inputs. Thus, writing
F for the test that the returned label is Z, we have

    F(d[z])       = [label of c.fallback.read es q = Z],
    mark(d[z],i)  ↔ Menu.label z = Z.

The second line is an equivalence by §3.2 and the
[definition of `mark`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L34-L45).
If F holds, averaging over z gives

    E_z [ F(d[z]) · (1 − [mark(d[z],i)]) ] ≥ 1 − m > 0.

Indeed §6 bounds the fraction of marked words by m,
and [`exact_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754Menu.lean#L91-L97) gives `24m<1`.
So on every such set of tapes on which the output test
strikes, it strikes even for some unmarked choices of z.
A coincidence of the fallback with one particular tape word
does not pay for this event.

Even the **later** snapshots are identical across these
choices. [`Service.next`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverService.lean#L42-L48)
prepends the same read at i. Thereafter the history length
is greater than i, since it was i before the ask. Indeed
an active command at i implies that all i previous commands
were active. Each step on this prefix added one event.
At any later active command, a sign is independent of z by
[`issued`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePrefix.lean#L45-L52).
A repeated ask uses the common cache. A fresh ask sees the
same fallback, or a [private read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L54-L79)
using the tape at the current history length, distinct
from i. The other data of the private read come from the
[fixed core and the common history](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L49-L62).
After termination nothing changes. This proves the assertion
by induction.

It follows that all marks away from i are unchanged. If
there is no other mark, the displayed lower bound still
holds with `alive c ss U d[z] N` in place of
`1 − [mark(d[z],i)]`. The same V can even be retained in
[`Coupled`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceCopied.lean#L33-L39).
Indeed each scheduled key is a function of the snapshot
through [`tick`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSchedule.lean#L73-L78)
and [`slot`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSlots.lean#L44-L60).
By the [definition of the schedule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSchedule.lean#L103-L110)
they are all unchanged, and the key at i is none because
the query is outside every selected region. Thus the
fixed-key equalities are unchanged and every copied-key
equality reads a coordinate other than i.

This is conditional on a first ask with this output. It
asserts neither that such an ask occurs on a physical win
nor that every additional hypothesis survives changing z.
A different response law or a proof that excludes F could
remove the obligation. The panel and the fair-tape mark
estimate by themselves do not.

### 4.2 Undo the two rows

In this section a chain starting at cut l has calls whose
output degrees run from `l−1` down to zero. If its final
endpoint is known genuine, start at e=0 and work backwards
through `e=0,…,l−1`. At each step the output just identified
is the selected label. Equality of the encoded numbers gives
equality of the labels by `encode_eq`. Section 3.3 gives
the genuine next operand and its membership in Cᵢ, hence
C*. That operand is either the output of the previous call
in execution order or the starting value at degree l. This
proves the induction. If `l=0` the endpoint itself fixes the
literal and no membership is obtained by this induction.

Use the bits `b₀,b₁` from the ticket, as in Ring and owner
trace §2. Starting with the two half endpoints obtained in §2
above, proceed as follows.

* On the opposite half this induction at `l=D₀` gives F2
  and membership at that cut if it is positive. For cut zero
  the owner packet fixes the literal and the sole waiver
  applies. The equality of this field is required in either
  case.
* On the active half the full seven unary steps identify
  the half pair result. Apply §3.3 at that pair. Both ordered
  quarter endpoints are genuine and both belong to C* at
  degree zero.
* On the opposite quarter the induction at `l=D₁` gives F3.
  For cut zero use the degree-zero membership just obtained
  from the half pair. There is no waiver here.
* On the active quarter the seven steps identify the quarter
  pair result. Section 4.1 now fixes F138 and gives both
  genuine row-two endpoints, in order, and membership of
  both zeros in C*.

These arguments are valid when a pair's two inputs are equal
or are authorized by distinct earlier issues. In particular a
zero-length mate is never used to infer availability from an
equality of values alone.

## 5. Rows two through forty-five

### 5.1 The actual array and which entries a coupling preserves

Use the L and E of Lower inputs §2. Here is the precise
identification with [`Bottom`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L2-L40).
Use p as a widened position and the 128-bit seed of that note
as `privateSeed sk`. This last assertion needs the upper 128
bits of the supplied table-model key to be the words at 16
and 24, low word first. Require the same table replies on
the actual array packets. On row j the array is only needed
for `i<min(2049,2^(d+j+1))`.

The packet of the array, with x and y the actual ordered
operands and zero nonce, is

```
231 + p·2^8 + (1 + (4096j+i)·64 + e)·2^72
    + y·2^254 + x·2^383.                                      (3)
```

This follows by distributing the shift in `test_layout`.
It applies also to a unary at this site with `y=0`. In
particular j, i and e are recovered by taking bits 90–95,
78–89 and 72–77 respectively, subtracting one from the last
field. Their values fit because `j≤45, i<2049, e+1≤36`.
The two disjoint 129-bit operand fields recover x and y
without a truncation. For the seed request x is the seed.

For every needed i the encoded value of
`layer (draw T) (privateSeed sk) p (45−j) i`, with its bound
proof supplied, equals `E(j,i)`. At j=45,
[`terminal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L42-L62)
first obtains the low 128 bits at 35, then the wide result
at 34, then `down` at 33 through 0. Unfold `down` by
induction on its degree to see that this is exactly (1) of
Lower inputs. At j below 45 use the predecessor layer at
the two children. They are in range as in Opening grant
§3. [`join`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L64-L80) puts the
level's pair result at its cap and then descends from one
less. Its index is `44−(44−j)=j`. The same induction applies.
At j=2 this has layer index 43. The child at a quarter site
i is literally `2i+β` by [`row_two`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L82-L90).
Thus `fromDraw` supplies exactly the ordered base for §4.

There are useful reductions in the agreement hypotheses.
Suppose U,V are related by the public
[`Coupled`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceCopied.lean#L33-L39)
for this panel and tape. Then the following are true.

* By `Coupled.preserved` and
  [`unchanged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePatch.lean#L37-L44)
  the tables agree on every nonlocal key. All of (3) for rows 2 through 45 is
  nonlocal by [`separate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L92-L107).
  Hence the whole array with the same seed agrees, including
  its intermediate marks. `base_eq` gives the same conclusion
  for just the bases. [`Bottom.external`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottom.lean#L102-L116)
  also proves the externality of the base. In particular
  its use does not require independence of the seed
  and the nonlocal portion of U.
* At p, take the key of any examined output of §3 with
  the original X. It is [`legitimate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportQueueSiteRead.lean#L109-L112)
  and so is not [`vacant`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverVacant.lean#L20-L22).
  Apply [`patch_safe`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServicePatch.lean#L45-L61)
  to obtain equality with the patch there. By
  [`key_local`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceNormalized.lean#L129-L135)
  and [`owner_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceAddress.lean#L33-L49)
  this is V at that key. The equality is of raw answers.
  In particular it applies at an examined nonce in §4.1.
* In fact **every** quarter pair and owner-root packet
  is fixed in this coupling. An assigned key would, by
  [`picked`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSchedule.lean#L73-L87) and
  [`slot_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSlots.lean#L34-L67), be the
  one-block key of a query in a selected region. Every such
  address is a unary of degree below 7 or a half pair at
  degree 7. To see this, take the middle output witness and
  the representation in `addresses`. Matching place fixes
  the corresponding constructor, row and degree. The packet
  clauses and `Ring.unique` exclude a quarter pair in row 1
  at degree 7. The [different packet kinds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754CallsAddress.lean#L98-L100)
  exclude an owner root. Now use `Coupled.fixed`. The
  internal owner merges are also fixed, by their low 16
  bits `6·2^8` as against the low byte 231 of a ring call
  and low 16 bits `5·2^8` of a root.

For another statement of what can change,
[`generated`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceSlots.lean#L44-L67)
requires an assigned key to be local and open in the
owner's actual configuration, and
[`copied_row`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceCopied.lean#L40-L68)
gives the corresponding installation assertion on a
row with an actual outcome. The latter uses an eligible
observation in its premise. The exclusions just proved
therefore remain necessary when applying it.

These are statements about U and V for this particular
assignment. They do not prove that the physical function
equals V on the cited packets. In particular
[`MenuConsistent`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L35-L38)
is restricted to selected regions. The last bullet also
explains why copying a fresh word to an unexamined quarter
or owner key would need a further argument. It does not
follow from `Coupled.copied` in the displayed construction.

### 5.2 Two explicit tests at a first access

Use the physical row, site and output degree in (3).
At any such site and degree reached by a verifying unary
or pair, fix the corresponding genuine packet in the array.
Define the operands of interest to be the next-degree
location of a unary, or the two child zeros of a pair.
Use the actual projection at this output degree, C of
Lower inputs at ordinary steps and W at `(45,34)`. To
avoid confusion with the closure Cᵢ, here write these
projections as `C₁₃₁` and `C₁₃₅`.

At the first public read of a packet in this class use two
tests.

* **Output.** If the packet differs from the genuine one,
  record equality of its projected reply with `L(j,i,e)`
  at this location.
* **Input.** If an operand of interest is missing from
  the prefix closure, take the first missing one, left
  before right for a pair. Record equality of the submitted
  operand in that slot with the genuine value there.

The choice of slot is well defined before checking the
operand values. The physical header fixes the type here
because the pair is at the cap of j below 45, the unaries
are below that cap, and the degree-35 seed request in row
45 is never executed by this verifier. Test the entire
operand, including the high bit when present. These
tests may be enlarged. In particular the input test can
hold on a packet with another incorrect operand. The
argument uses only the implication on genuine packets.

If an actual output at that occurrence is genuine and
neither test holds, the whole packet equals the genuine
one by the first test. Thus all its operands agree by (3).
If any required location had been missing at first use,
then the second test would have held on its first missing
slot. Therefore **all** the input locations belong to
that prefix closure. This proves their membership in C*
even for a replay of a much earlier access. It does not
invoke inverse propagation through the closure rules.

### 5.3 Induction and the two exceptional cuts

By §4.2 the two endpoints of row two in their actual
order are genuine and their two locations at zero belong
to C*. For j from 2 through 45, assume this for the ordered
pair from row j. The bit `bⱼ` identifies the active member
and the mate, using the site formulas of Opening grant
§3. This ordering also applies when two deeper paths met
modulo 2049.

At the mate, use the backwards induction of §4.2 with
`l=Dⱼ`, using §5.2 for each call. If l is zero, use the
endpoint assertion just assumed. Either way the literal
`F_(2+j)` is genuine and `(j,vⱼ,Dⱼ)∈C*`. At the active
site for `j<45`, undo the full unary run to its cap. Now
apply §5.2 to the genuine pair output at the cap. The
children are exactly `s(uⱼ,0),s(uⱼ,1)`, so this gives
the inductive assertion for j+1.

At row 45 the active run starts from F1 with
`l=13+D₄₆`. In decreasing execution order the first
degree is `l−1`. In increasing order of the proof the
only special transitions are the following.

| Required output | Genuine argument recovered |
|---|---|
| Degree 33, projected by `C₁₃₁` | Degree 34, projected by `C₁₃₅` |
| Degree 34, projected by `C₁₃₅` | Degree 35, the low 128 bits of the seed reply |

For `l=34` the induction ends with the first line. For
`l=35` it uses both lines. For `l≤33` neither is needed.
In particular one should not assume an arbitrary submitted
F1 fits the ordinary radix, nor that it is already below
`2^128` for cut 35. Bytes gives `F1<135·2^121<2^129`.
Equality of the full operand then proves the stronger bound
when needed. There is no step back from degree 35 to the
secret. This proves equality of F1 and membership at the
active cut. The mate never uses either exceptional transition
because `D₄₅≤13`.

We have now obtained all the literal equalities of (3)
in Lower inputs §5, including the nonce, and separately
the membership tests of Opening grant §4 with precisely
its waiver. Applying that equivalence proves
[`Scan2754P.event`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754FinalPEvent.lean#L40-L46)
applied to `Π,b.sd,g`.
The helper list belongs to the same processed history as
the first reads. This proves the claimed alternative.

## 6. Which rates follow

For the specific tape test (1) there is a direct estimate.
Write

```
m = ceil(2^64/131) / 2^185 .
```

This is [`Menu.m`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754Menu.lean#L92-L107).
With c, ss and U fixed, at time i, changing the ith tape
word leaves both the next target and survival to i unchanged.
For each fixed target the fraction of all 256-bit words that
give it is at most m, and the empty target gives zero. This is
[`targetRate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L46-L64),
also [`raw_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOutput.lean#L20-L36)
at a fixed menu. Resample this one word on the fair tape
and average. The drop in mean survival from i to i+1 is
at most m times mean survival at i, exactly
[`oneOutput`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L82-L98).
Consequently mean survival through N is at least
`(1−m)^N` by induction from one. If the comparison has
already included this drop, (1) incurs no second charge.

In fact [`Services.both`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/91188e48cc1f0f0585a26cd6e181af4019b09f77/src/Uniform2754TransportBottomDriverOuterServiceBudget.lean#L44-L71)
uses `oneOutput` together with the price sum in a single
process. At fixed U, c, ss and initial table B, with
`Menu.c≤x` and `floorQ≤x≤1` it gives

    E_fair [Σᵢ price c ss dTape B U i + (1−alive c ss U dTape N)]
        ≤ cost x N.

In the counted application of §§1.2–1.3 the right side is
**`cost x (Q−2)`**. Both the tape size and the charge depend
on the same Q as the counted win. Using fewer actual events
does not by itself replace the length in this bound.
The estimate cannot cover
a late first read, an arbitrary response word, or an
additional test just by naming it a mark.

There are two other elementary counting statements.

* If a **different** response word is uniform conditional
  on the information fixing the output test and the choice
  of request, its chance of matching a single retained target
  is at most `2m` for M, and at most m for either `C₁₃₁` or
  `C₁₃₅`. Indeed one fixes 120 or 121 low bits. Independently
  the third 64-bit limb has at most `ceil(2^64/ρ)` choices
  for a specified residue, where ρ is 131 or 135. The
  remaining bits are free. This counts the whole fibre even
  if the proposed reply came from a request with two
  incorrect operands.
* For fixed seed, p and width, take a product of independent
  uniform words on the cells of (3), independently of any
  other data already fixed. Compute the reference array
  row by row from 45 down to 2, and within each site from
  its largest degree downwards. At each step the earlier
  words determine the operands. The header in (3) has not
  occurred earlier in this order, so the chosen cell is
  fresh. Conditional on the exact earlier choices and
  words, every completion on the other cells still has
  the original product law. This follows by induction
  since requiring a specified next word fixes just one
  previously free coordinate. Thus the raw words in this
  order are independent uniforms. The intermediate
  projections have the corresponding product law, with
  mass bound m except that the degree-35 value has bound
  `2^−128`. Computing one site once suffices even when
  several later packets refer to it.

The second calculation is **before** conditioning on
selection, signing and the public history. An input test
in §§4–5 would need a bound at the observed prefix, or
an averaging argument that pays for conditioning. Neither
calculation supplies that bound. The same issue arises for
an unexamined output if the response rule does not supply
the independent word. In particular none of the counts
licenses resampling a key that §5.1 proved fixed.

The tests here concern a specified physical reference.
To use the implication on an adaptively chosen terminal
trace, one must cover its possible sites on the original
history. The argument does not assign a per-ticket sum or
choose a new target after seeing an answer. One still needs
the common service path, its agreement with the actual
issued bytes and reads, the stated release and menu inputs,
the upper descent into §2, and payment for the remaining
events on that same law. The structural implication alone
makes no claim to a numerical saving.
