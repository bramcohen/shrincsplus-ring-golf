# Using the current opening for the route and the grant

Paper proof for the 2,752-byte reduction at K = 5713. Lean
references are to `a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Status](Uniform2754WorkerThreeStatus.md) for the installed
law and the comparison, and
[Opening grant](Uniform2754WorkerThreeOpeningGrant.md)
for the demands at a processed issue.

## 1. Statement

[Opening grant §6.4](Uniform2754WorkerThreeOpeningGrant.md#64-interface-boundary)
points out that `Common.choice` and a local `grant` do not
take the current lookup result as an argument. This note
allows both to use that result and the results of **all
earlier processed signs**. In particular a returned signature
of `none` need not be used to reconstruct a lookup result.
One can use the exact projected release sets of Opening grant
§5 for subsequent private reads.

There are two computations to distinguish.

* At fixed starts and digest table the opening function O
  is fixed. Specialize the panel to O. Use the existing
  per-class menu estimate on the **original** tree.
* To average the price, build one reader before drawing
  starts and the digest table. In that reader save each
  opening in the internal event for its sign. The reader
  can now reconstruct exactly the part of O needed for
  the next transition. Erasing the saved values gives the
  first computation, step for step.

The size change below is internal to the second computation.
There is no change to any submitted image, signature, log,
player input, verification request, tape length or counter.
The internal data are supplied by the already charged
lookup. This is a new application of `Meter.posted_pay`.
We do not claim that `Network.rows` passes an opening to a
grant, or that `Routed` relates two different signature types.

**Claim.** Keep the key, mask, failure sets, `amount` and
coin law of Status §§2–6. Allow the panel choices in §2 below.
For each usable key, let a clear source mean

1. no active row guesses with value at least one,
2. no mark on the tape,
3. no signal in the terminal digest core.

All three tests and the move are specified in §§4–6.
Then the conclusions (1)–(3) of Status hold with this
reader as driver and with residual equal to the probability
of a clear source and a moved kept win. In particular use
the same driver at every permitted lifetime and price row.
The equality of observed and kept rewards and the
destination test in Status (15) continue to hold.
The route and grants may use the current ticket without any
extra charge. The paper proof does not give a new bound
on the residual.

## 2. A panel specialized at a fixed opening function

Use `q = Q−2` and a key k as in Status. Write S for its
nonempty class and b for its vector of success bits. At
usable k let G be the appropriate game there and δ its
configuration. Use the [types](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnDraws.lean#L17-L25)
r of starts, h of digest options, i of fibres, and set

    Ticket = Option (Salt × Answer),
    O m    = opening δ r h m.

Here [`Answer = Fin (2^256)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754DrawDigest.lean#L9-L13). See [`opening`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSync.lean#L14-L20).
Use H₀ for a reverse public history es with a ticket
attached to every issue. Include issues with absent payload
and issues with absent ticket. These are separate facts.
For fixed O, `decorate O es` attaches `O m` at each
`.issue m a`, leaving every `.read` intact. It commutes with
taking any earlier history by removing a prefix of es.

### 2.1 Data fixed before drawing r,h,i,T,d

Use [`Common` and `Spec`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L33-L61)
at the **original** sizes. Keep the four fields of each
success test from Status §3. Also fix `again` and `visits`
at k. Use the programs, pk and tp there, with the player
capped by `underCap player q`. Write P for the resulting
[compiled tree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L30-L48). It is common to all
the following specializations.

Fix arbitrary total rules of the following forms at k.

| Rule | Arguments | Value |
|---|---|---|
| Route | H₀, message m, current ticket y | optional place |
| Ordinary fallback | H₀, query j | 256-bit reply |
| Issue fallback | H₀, m, y | optional original signature |
| Local grant | local data, H₀, m, y | Boolean set of local coordinates |
| Local payload | local data, H₀, m, y, local view | optional original signature |

The local data are p and precisely the three arguments of
`(ss p).src`, namely evidence, output cursor and exclusions.
The local coordinates are `Owner m′ × Coord` for the width
m′ at p. The rules have no other argument for the local
table. They may use k, including the status bits. The
ordinary fallback is required only off the framed digest
queries. Further independent auxiliary coins, if needed,
may be included in the key before applying this statement.

### 2.2 Specialization

Now fix r,h,i. In the actual panel use the rule table with
`H₀ = decorate O es` and `y = O m` wherever applicable.
For the common fallback read at a query j with
`frame j = some z` return `i (z,h z)`. Else use the
ordinary fallback. This supplies the two fields of
[`Replies`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L33-L41). For the local
[`Service`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L18-L23) use the grant and
payload above and any fixed answer function, for example
all zeros. Its answer field is unused in
[`portion` and `suppliedService`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L63-L87).
Call the specialized data c,ss.

These are now ordinary fixed arguments to `response c ss T d`.
In particular the grant and choice have the required types
because O is fixed. The same c and ss must be used throughout
the price estimate at these r,h,i. One may not change them
in response to a different source T or tape d.

For each T the outcomes, menu data and `atQuery c ss T`
are independent of r,h,i and d. Indeed at a place the
[core](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L49-L54)
uses the fixed width, position, key, policy and fuel for
the [actual outcome and menus](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverConserve.lean#L38-L47).
The cursor, if present, is unique since the run is a
function. Thus the active bit is the one in Status §3,
and [`atQuery`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L34-L44)
uses the same target. In particular

    accepted Rₑ c ss b = S.                                       (1)

This is the unfolding in Status (6), without needing an
adapter. Only the part computing the responses uses the
changing grant, payload or route.

## 3. Recording a lookup without adding an action

### 3.1 An internal reply type

Use [`Sizes` and `Bytes`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Parameters.lean#L63-L87)
with signature size `s+44` for the internal reader, where s
is the original signature byte size. We need an encoder

    enc : Ticket × Option (Bytes s) → Option (Bytes (s+44))

with a total left inverse dec. For example always return
`some`. In the low 8s bits put the signature or zeros,
then its presence bit. Put the 92-bit salt representative
and the 256-bit answer in the next 348 bits, with zeros for
an absent ticket, then its presence bit. Fill the last two
bits with zeros. Indeed `8s+1+348+1+2 = 8(s+44)`.
Read the fields back by quotient and remainder. The salt
is taken modulo `2^92` and the answer already fits its
finite type. On a missing outer option use two absent
values. Any convention on unused encodings giving a total
function suffices. Thus

    dec (enc (y,a)) = (y,a)

even for a present all-zero signature or ticket. This is a
2,796-byte internal value when s is 2,752.

Translate a [raw tree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L12-L25) by recursion.

    J(done z)    = done z
    J(ask j f)   = ask j (fun w => J(f w))
    J(sign m f)  = sign m (fun u => J(f (dec u).2))

Thus only the original signature option is passed to the
continuation. In particular P was compiled at the original
sizes **before** J was applied. Its log updates and its
[final check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L32-L47) use that option. All the
verifier asks in the original continuation are still asks.

For each permitted lifetime L, `P.Safe L` by
[`under_safe`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverUnderCap.lean#L27-L35).
Then `(J P).Safe L`. Induct on P for all L using
[`Raw.Safe`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLimitedSafe.lean#L15-L19). A done has no
condition. An ask uses the same hypothesis for every reply.
At a sign the premise excludes zero L. At `L=l+1` it gives
safety with l remaining for **every** original option, so
apply it to `(dec u).2` for each u, even a malformed one.

### 3.2 The reader channel

For a reverse history e′ at the internal sizes let `unpack e′`
leave reads unchanged and decode each issue reply into its
ticket and original option. Let `erase e′` additionally
forget the ticket. Both operations preserve length. For any j,

    cached j (erase e′) = cached j e′,                              (2)

by induction using [`cached`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L23-L30).
At fixed O write `pack O es` for the internal history which
encodes `decorate O es`. The two operations on this history
recover `decorate O es` and es, respectively.

Fix k,T,i before sampling r,h. For each tape d define a
[`Channel`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L20-L36) V(d) at the internal
sizes, on `Empty × Coord`. Its own grant is false and it
ignores its empty view. Its rules can consult T, including
the results of the fixed success tests, since this is the
reader at a **fixed** T. The menu prices on the original
tree will still be taken with a service that is fixed
before T. Use `H₀ = unpack e′` and `es = erase e′`.

At every active place p, get the actual data, menu, study
and service arguments of [`readout`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L54-L69)
from T. This step uses no instance of O. To recover the
earlier released set at p from H₀, process H₀ oldest first.

* Start with the empty set.
* At a read leave the set unchanged.
* At `issue m (y,a)` use the local grant rule on the
  strict preceding decorated history, m and y. Take the
  closure of the union of the old set with this grant.

Write Uₚ for the result. It is defined even for histories
whose issues are mutually inconsistent. On `pack O es` it
is exactly [`publicSet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverClosure.lean#L45-L56) of the
specialized service at p and es, by induction. At each step
the strict preceding history is precisely the decoration of
the corresponding tail, with the correct ticket even when
a was absent.

The three answer fields of V(d) are as follows.

1. **Payload at m with lookup result y.** Apply the route
   rule on H₀,m,y. If it names an active p, take the
   closure of Uₚ union the grant at H₀,m,y. Use
   [the visible view](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverPublic.lean#L21-L26)
   of the original selected coordinates at that set
   and the local payload rule. Otherwise use the issue
   fallback. In both cases let a be the resulting original
   option and return `enc (y,a)`.
2. **Fibre at j with digest option z.** If `frame j = some l`
   use `i (l,z)`. Otherwise use zero.
3. **Other at j.** Use the [joined read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePanel.lean#L54-L79)
   on es with Uₚ supplying the earlier release at the
   located place. Explicitly, on an active located place p,
   selected query and `es.length < q`, apply the resolver of
   `portion` with that view, T's physical draw and the word
   `d(es.length)`. Otherwise use the ordinary fallback on H₀,j.

These definitions use only the local data, rules and
draws specified above. The actual choice to make a sign or
read and its history are supplied by the translated tree.
A grant computed for a hypothetical next sign does not
enter Uₚ until the sign has an event.

### 3.3 Timing and fibre dependence

For [`Timed V 0`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLiveTimed.lean#L40-L47) compare two tapes
with equal words at index j and any internal history of
length j, for `j<q`. The decoded history, all Uₚ and the
choices in step 1 are identical as functions of their
arguments. The grant of V is constant. The fibre field is
independent of d. Step 3 has only the displayed dependence
on word j. This proves equality of all four fields at that
history. No assertion that this history occurs is needed.

At fixed T,d the family over i satisfies
[`Public`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPublic.lean#L30-L40).
Indeed grant, payload and other are identical functions
for all i. A framed fibre reply uses just `i (l,z)` at
the one index being compared. Thus the projected player
is a [`PublicPlayer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPatch.lean#L50-L55)
using the internal sizes, empty coordinate domain, this
family, `zeroLabel` and `J P`. The definitions of
[`proj`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverMatched.lean#L37-L42) at `frame` and
[`project`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L57-L65) agree by the same
recursion. Public here refers to this precise dependence
on i at fixed other parameters. It does not disclose
the list of tickets to the original player.

## 4. Replay at the same indices

Use the [gauge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L15-L24)
B with `x = zeroLabel` and `predict = atQuery c ss T`.
By §2 this is fixed before r,h,i,d.
[`off_target`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPhysical.lean#L35-L47)
gives its last field. The prediction uses the query
alone at this fixed T. Put

    A d = ((V(d)).project B.x (J P) [] (fun _ => false)).player,
    R d = Meter.reward B (J P) d (V(d)).

These are [the player and reward](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L41-L47)
for the posted estimate. Now evaluate with r,h fixed.

### 4.1 Sessions

Compare [the original snapshot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePrefix.lean#L33-L55)
using c,ss,T,d with the service
[`V(d).responding frame h O`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverSegment.lean#L25-L33)
on J P. At each index, if the original command and history
are `(t,es)`, the translated command and history are

    (J t, pack O es).                                              (3)

The translated coordinate state is empty. Induct starting
with P and the empty history, using
[`Service.next`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L39-L53).

1. A done state remains done with the same result.
2. On an ask j use (2). A cached result is returned on
   both sides. On a fresh framed ask with `frame j = some l`,
   [`frame_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L39-L59)
   places j among the tag-three queries of Status §2.1.
   No such j is in any selected region. Indeed a witness
   would give a ring or owner-root packet by the argument
   of Status §5.2, contradicting the low tag. Hence the
   [original fallback](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L91-L102)
   returns `i (l,h l)`, precisely the translated fibre
   response. On a fresh unframed ask the views agree by
   §3.2 and the same place is located. Both panels use the
   same active test, and on a private read they have the
   same resolver arguments including the index `es.length`.
   If any test for that read fails the two fallbacks agree.
   The same reply is fed to both continuations. Prepending
   the read commutes with packing.
3. On a sign m the ticket in the responding service is
   `O m`. Hence the two routes agree. When a row is used
   the current grant and the public set in the two
   evaluations agree by §3.2. The same closure, original
   entries and local payload give the same option a. In
   the fallback case the same issue rule gives a. The
   original continuation uses a. The translated one uses
   `(dec (enc (O m,a))).2 = a` and the new issue entry is
   precisely the packed one. There is one history increment,
   also when a is absent.

This compares two serviced sessions. It does not suppose
that either service agrees with the physical signer.

### 4.2 Which opening the reader actually receives

For any permitted L put

    Z_L = (erun δ r h (A d) q L emptyCore).1.

Use [`projects`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverProjection.lean#L23-L60) with
[`tinv_empty`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnEagerInv.lean#L232-L238).
This identifies the eager computation with
[`track`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L72-L105), on J P with the empty
history, q actions and L signs. At a processed sign
[`askSign_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSync.lean#L35-L44) supplies the very
ticket `O m`, including the absent case. At a framed read
[`askHash_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSync.lean#L25-L34) supplies `h l`.
Both preserve the invariant. The ordinary cache may
supply the returned word, but the framed lookup still
updates the core. An unframed read leaves the core fixed.

More explicitly, after each processed step the session
arguments of `track` are exactly the translated ones of
(3), and its core is the following annotation on the
original serviced events so far.

| Event | Core operation |
|---|---|
| Read with `frame j = some (x,m)` | `askHash δ r h x m` |
| Other read | Identity |
| Issue on m, any response | `askSign δ r h m` |

Induct using `tickAsk` and `tickSign`. Before an active
step the current tree is safe at the remaining sign
allowance by the induction in §3.1, so a sign at zero
allowance cannot occur. A done, or exhaustion of the q
steps, ends this annotation. There is no event or grant
for a proposed sign after stopping. Thus Z_L is the
terminal annotated core of precisely this prefix. In
particular when agreement with a physical counted win
is proved through its last event, the annotation is
the one in [Issue log §6](Uniform2754WorkerThreeIssueLog.md#6-which-log-entries-the-core-records),
including its verifier reads. This conclusion requires agreement on the path through
the last event. Equality of final counts alone is insufficient.

Let Z denote `Z_(2^40)`. For every other permitted L
we have `L=q≤2^40`, so
[`Scene.both`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPack.lean#L50-L68)
gives `Z_L = Z` since both sign allowances are at
least q in this case. In the case `q>2^40` only
`2^40` is permitted. The tag used below is always
[`signal G Z`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSignal.lean#L15-L20).

## 5. The price at each fixed T

The reader uses [`readout`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverVisible.lean#L41-L56)
at Z_L, which evaluates reward on the core with `otherBad`
set to false. This update changes neither `digestAt` nor
`signedAt` by [`IsSignedAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnEagerInv.lean#L311-L313)
and [their definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReadout.lean#L17-L23).
Apply [`states_from_terminal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRecoveredStates.lean#L26-L50)
with B.x, J P, q, L, `emptyCore` and `tinv_empty`. Its
terminal core is exactly Z_L by [`ending`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverCapped.lean#L57-L63).
Consequently every state used by `Meter.revised` in the
reward is the [observation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverObserve.lean#L25-L30) of the
translated session in (3) at that index. This invokes a
terminal replay theorem, without substituting a terminal
cache for an earlier public release set.

At each `j : Fin q` compare the
[unit fee and mark](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterBase.lean#L45-L52)
of this observation with the original session.

* A done gives no observation, zero fee and no mark.
  A sign also has zero fee and no mark. Indeed both have
  the sentinel request, outside the packet set.
* At an ask, the request address and test for an empty
  cache entry match by (2),(3). The predictor B uses
  exactly the original target and the tape word at j is
  identical. The unit fee in the reader is the original
  `flatFee`, even on a repeat, and the mark holds iff
  [`Services.mark`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceMark.lean#L34-L45)
  holds at j. In particular a repeat cannot create a mark.

These are the two cases of [the observation identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPhysical.lean#L48-L59)
after erasure. By [`flat_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPhysical.lean#L60-L81),
with `B₀ = Network.baseTable`, that unit fee bounds

    price c ss d B₀ T j.

Fix the tag function at r,h,i by setting `tag T d` to
`signal G Z`, using the corresponding T,d in §4.2.
As `Z_L = Z`, the signal term of the reader is exactly
this tag. The other hit term is the existence of a mark,
equivalent to `alive c ss T d q ≠ 1`. Therefore the
reader's disjunction has indicator equal to
[`premium c ss Q T d tag`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSignal.lean#L36-L40).
Adding the unit fee bounds gives, at each d,r,h,

    [bill c ss Q T d tag B₀]₊ ≤ Reader.readout G (R d) Z_L.        (4)

The left side is a single premium plus a sum of prices.
They are [nonnegative](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterReader.lean#L36-L46).
Averaging (4) over the independent starts, h and d gives
an upper bound by the mean over d of

    Reader.tables G (decodeLaw decₖ) (A d) q L (R d),

where decₖ is the **digest** decoder of Status §5.1.
Here (9) of that note supplies the required option law
and `G.oth = pure false`. The equality of the starting
distributions is also proved there. Apply
[`Meter.posted_pay`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPosted.lean#L81-L91)
at B, J P, G, L, V and any row w. We have checked the
other two inputs, safety of J P and `Timed V 0`, in §3.
Its [posted price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLists.lean#L45-L58)
is the cast of [`Strong2754P.quote`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPSchedule.lean#L85-L88)
at exactly L,w. We conclude, at fixed k,T,i,

    E_{r,h,d} bill c ss Q T d tag B₀
         ≤ E_d Strong2754P.quote q G (A d) L w.                   (5)

Both sides are finite rational means. To pass back from
casts, each quote is nonnegative by the same termwise
proof as [`nonnegative_quote`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterQuote.lean#L33-L39).
The sample weights are nonnegative, `rates` gives the
bounds used by `bounds` for the first cost, and `leaveNN`
applies to the second. The left side uses the preceding
nonnegativity of the bill. This proves (5) without a
single fixed `Engine` that has access to O in its channel.

## 6. The menu average and the comparison

At fixed k,r,h,i put F(U) equal to the kept win indicator
of Status §5.2, on the full reconstructed physical oracle
with Y given by `combined i h`. Keep the original program
and player in this test. Let

    W = dest c ss T d,
    λ = loss c ss d B₀ T,
    ν = premium c ss Q T d tag.

This is the move of [Status §6.1](Uniform2754WorkerThreeStatus.md#61-move-and-trim-at-fixed-krih)
using the specialized c and ss. By (1),
[`opened`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceOpen.lean#L65-L74) and
[`reindex`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReindex.lean#L19-L45),
W is uniform on S for T uniform on S and d fair. In
particular

    E_{T∈S} F(T) = E_{T∈S,d} F(W).                                (6)

The dependence of c,ss on O causes no problem here.
They are fixed during this move. The proof of the
destination test, Status (15), goes through unchanged.

Here is a direct proof of the needed version of (12)–(13)
of Status for this different tag. Both λ and ν are flags by
[the flag identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLinearity.lean#L57-L71).
By [`loss_eq_one_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLossRows.lean#L60-L77)
and §5, `λ=ν=0` is exactly the clear test in §1. Pointwise

    F(W) ≤ λ + ν + 1[clear] F(W) − 1[λ=ν=1].

For two zeros there is equality. Otherwise the right side
is one. Apply [`charge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServicePrice.lean#L68-L84)
on the original sizes at Rₑ, c, ss, d, B₀, b. By (1), at
**each fixed d**, the S-mean of λ is bounded by the
S-mean of `∑ j, price c ss d B₀ T j`. There is no such
pointwise replacement of λ. Average in d and use (6) to get

    E_{T∈S} F(T)
        ≤ E_{T∈S,d} (bill c ss Q T d tag B₀
                       + 1[clear] F(W) − 1[λ=ν=1]).                (7)

This uses the original menu service with the specialized
grant. An unconstrained service allowed to see T before
applying `charge` would not justify (7).

Finally average (7) over i,r,h. Apply (5) to its bill by
exchanging the independent draws at k. The left side after
casting is exactly `amount k` by Status (10). The driver
for `((i,T),d)` is now `A d`, defined from i,T in §4.
The input, common finite coin type, coin law and `n=0`
are as in Status §6.3. On unusable keys any fixed
driver of the same type suffices, for example `.done`.
For strong keys use any permitted L and w. For other usable
keys take `L=2^40` and any w. This gives
[`Comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPAveraged.lean#L65-L86)
with gap on usable keys the cast of

    Pr_{T∈S,r,i,h,d}[clear ∧ F(W)=1],

or the positive part after subtracting the overlap
probability on those same draws. Use gap zero on
unusable keys. No assumption about agreement of
the physical responses was used in (4)–(7).

## 7. The actual choice of release sets

Here is a specialization through the grant, including the
effect on off-route rows. It leaves the construction of
the full payload and ordinary fallback separate.

Use the tuple packing of Status §4.2 and at every packed
tuple choose the width with `2^d` owners given in
[Opening grant §1.1](Uniform2754WorkerThreeOpeningGrant.md#11-place-route-and-tier).
For a present ticket `some (x,g)` passing the limb test,
use `Draw2754P.read` at Π to get the tuple and lower
ticket t. Route to its packed place p. In the absent or
invalid case take no place. At an active place p form the
set of lower tickets for p from the annotated issues of
H₀, including each present valid ticket there independently
of its signature option. Extend the set by t if the current
ticket routes to p. Grant precisely the projected set
[`G(H′)`](Uniform2754WorkerThreeOpeningGrant.md#51-forward-closure-and-grants)
of Opening grant §5.1 for this extended set. At places not
in the image use an empty grant.

This is a rule of §2.1. At every processed prefix, on
every active row, Uₚ of §3.2 is exactly the projected
set from that prefix. Indeed the assertion holds at the
empty prefix. On a read neither side changes. On a sign
the extended set of tickets contains the earlier one.
Its projection is forward and contains the old projection,
so taking closure after union with the grant gives exactly
the new projection. This holds also on an off-route row
where the projection is unchanged. The updated view on
the selected row is already available in §3.2 step 1.
If this row is inactive, `joined` uses its issue fallback.
No local grant on another row takes its place.

On the support of the draws, a present ticket has passed
the limb test by [Issue log §5.1](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table).
Thus by §4.2 and [the helper list identity](Uniform2754WorkerThreeOpeningGrant.md#2-exactly-the-helpers-of-a-processed-prefix)
the set just computed is the one gathered at that place
from the core's `sd`. Duplicated messages return the same
opening. Different messages giving the same g can add two
entries to the list, but still give just one element of
the set. The argument uses the result of the processed
lookup regardless of the delivered response.

In particular the [two possible current demands](Uniform2754WorkerThreeOpeningGrant.md#52-the-current-demands)
for the lower fields are granted at their own issue. This
solves the timing and routing question in Opening grant
§6 without reconstructing a digest from a signature.
There is no use of a constant opening function on the
past. The actual equality of the revealed values with
the desired machine values remains a separate question.

### 7.1 Remaining physical inputs

On a clear source, every first public read within an
active selected region already agrees with the moved
oracle. Indeed `W = dest c ss T d` supplies coupling,
and the argument for consistency in Status §5.2 supplies
[`MenuConsistent`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L33-L48)
at W. Use [`reads`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceActive.lean#L103-L126)
with the inside witness, which discharges the outside
premise by contradiction. Framed reads agree on first
access by §4.1 and the definition of the reconstructed
oracle. Repeats agree whenever their first replies did.

Under the hypotheses of [Lower descent §1.3](Uniform2754WorkerThreeLowerDescent.md#13-transferring-the-time-bound),
the remaining comparisons are therefore the following,
each on the common prefix up to the first disagreement.

* At an unframed first ask outside all active selected
  regions, the ordinary fallback must return the actual
  full reply.
* At a sign the issued option must agree including all
  the bytes. On a kept table use a compatible mask or
  charge a failure of compatibility. It gives the actual
  opening by [Issue log §5.2](Uniform2754WorkerThreeIssueLog.md#52-identification-at-issue).
  To use an active service one must still supply the
  indicated selected data, such as a fixed half endpoint
  at cut zero, a selected nonce index and the other fields
  needed to pack the signature.

The rule table of §2.1 does not by itself supply these
data. For example, an unframed read of a quarter pair not
in a selected region cannot be answered from T by just
declaring that the ordinary fallback reads T. That would
invalidate the use of `charge` at fixed c,ss. Finally,
an agreeing path still needs the verifier descent and
bounds for the remaining exceptional events. The change
here is to the paper comparison, with no Lean build or
numerical credit claimed.
