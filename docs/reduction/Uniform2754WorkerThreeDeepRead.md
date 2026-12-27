# Serving the lower rows and assembling the issued string

Paper proof for K = 5713. Lean references are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Physical menu](Uniform2754WorkerThreePhysicalMenu.md)
for the normalized owner blocks, and
[Reader fees](Uniform2754WorkerThreeReaderFees.md)
for the posted price.

## 1. Statement

The lower input tests can be paid **on the same reader**
as the middle and owner tests of Physical menu. This
includes a quarter read at a failed place, all 44 deeper
rows and the two secret halves. The bound holds at every usable
key k of §2 on the unfiltered reader experiment.
There is no conditioning of this estimate on issue,
verification, `All` or avoidance of an earlier test.

In the construction below the following statements hold.

1. The physical table at the destination has the installed
   law. Until a named input event, the lower and seed
   answers agree in full on the serviced history. This
   assertion includes repeats. It does not need avoidance
   of the output tests.
2. On a common prefix a successful sign at an active place
   gets the physical string, byte for byte, using only
   the current grant and permitted higher data. The claim
   applies also to an issuing prefix before any later
   failure, under the explicit conditions in §5.2.
3. At an active verification place, given the upper
   identification in §6, a successful verification on
   the common history implies the lower event in the
   digest game or a paid test. This is the physical
   version of [Lower descent](Uniform2754WorkerThreeLowerDescent.md).
   It does not require the auxiliary selection or its
   patch relation.

For the proof here the higher tree data can still be
fixed in full, with the seed positions deferred. This
suffices to state the payload rule and prove 1–3. To
obtain the upper identification with a price, one
may sample those data more finely and restrict their
use by the channel. The properties required of such
a replacement are given below. The price of reaching
an inactive issuing place, the upper identification,
the mask moment bounds and the final total are separate.

Write

    f = 2^−128,      c = (256/131 + 2^−51) f,
    m = ceil(2^64/131) / 2^185,    v = ceil(2^64/135) / 2^185.

Here C and W are the retained projections with 121
low bits and the third limb reduced modulo 131 and
135 respectively. Write 𝒞 for the location closure of
[Opening grant §3](Uniform2754WorkerThreeOpeningGrant.md#3-a-finite-closure-at-a-single-place).

### 1.1 Inputs and notation

The array law of §2.1, the closure rules for 𝒞, the
reachable site ranges and the signer layout are
unrefereed inputs to this argument. In particular
the physical tuple gives `p < 412 · 2^28` by
[Status §4.2](Uniform2754WorkerThreeStatus.md#42-a-joint-failure-moment).
A packet field in `Fin (2^48)` alone gives only
the wider range.

## 2. Draw the addresses after the labels

### 2.1 The independent sources

Use the finite domain of
[Status §2](Uniform2754WorkerThreeStatus.md#2-separate-the-coordinates-on-the-installed-draw)
and its notation for one-block addresses. Write sk in
increasing limb order as two independent uniform
128-bit values α, σ. Let p range over the packed tuples
of [Status §4.2](Uniform2754WorkerThreeStatus.md#42-a-joint-failure-moment).
Use n owners at p, determined by that tuple as in
[Lower inputs §2.1](Uniform2754WorkerThreeLowerInputs.md#21-arithmetic-of-one-site).

First reserve the following three disjoint sets.

* M is the message family, exactly all frames by
  [`frame_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L39-L58).
* Use Bₚ from
  [Physical menu §2](Uniform2754WorkerThreePhysicalMenu.md#2-a-larger-independent-block-at-p)
  at every p, including all its owner joins and HT0 draws.
* At p reserve all
  [`Bottom.packet`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L8-L36)
  at rows `2≤j≤45`, sites `0≤i<min(2049,n·2^(j+1))`
  and degrees `0≤e≤Aⱼ` with
  [these caps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L63-L77).
  Allow **all** pairs of 129-bit operands, also at
  unary and seed locations. Call this the deep set.

These last addresses have low byte 231, and their
row field starts at bit 90. Only ring addresses in
Bₚ can have that byte, and only with row 0 or 1.
For the other one-block addresses and every longer
query draw an independent uniform **background** word
at each address. Keep these words even where the
following installation will supersede them.

Draw the layout and its raw coefficient replies by
[`installedDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransfer.lean#L130-L141).
Extend these to the array in
[Changing the base §3](Uniform2754WorkerThreeRebase.md#3-supplying-the-higher-data-before-the-key),
using independent uniform words at the extra indices.
Use these two placements in the physical table.

| Family | First eight 64-bit words in order | Installed value |
|---|---|---|
| Coefficients and extension | `u,w,σ₀,σ₁,0,0,0,0`, low byte of u equal to 1 | Array entry at `u,w` |
| Salt seed for message m′ | `2,α₀,α₁,m′₀,m′₁,m′₂,m′₃,0` | `2^92 a(m′)+r(m′)` |

The subscripts are consecutive limbs, low first.
Use independent uniform 164-bit a and 92-bit starts r
by message. In the first row the installed pairs are
distinct and independent of σ by
[the header and index formulas](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754ImagesAddress.lean#L6-L49)
and [the seed placement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29TreePackets.lean#L24-L32).
For the second use
[`block` and `seed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HonestSaltWire.lean#L15-L31).
All those addresses are outside the three reserved
sets. At fixed sk this is exactly the conditional
law at those addresses. In particular displacing a
background word at an extra index in the first row
just replaces it with another independent uniform word.

Take e° to contain the higher data of Physical menu
§2.1, the coefficient array, independent background,
a and the fixed player tape. The higher data use
background at ordinary addresses and use the array
**by index** for coefficient replies. Include no seed
location, no α or σ and no starts. In defining the
higher paths, masks and tₚ by possible extensions, vary
all as yet unspecified data. Use only the higher answers
and coefficient array in defining the set of possible
extensions. In particular vary the ordinary data
outside those higher reads too, even where we have
already drawn independent background words. Changing the base §3 and Physical menu §2.1
give the common higher inputs before sampling the Bₚ.

Use the independent normalized blocks and physical
statuses sₚ of Physical menu §§2–3. Take `k=(e°,s)`,
including the higher failure sets and taking the leaf
set as in [Changing the base (2)](Uniform2754WorkerThreeRebase.md#42-compatible-physical-bits).
The displayed independent draws are a factorization
of the experiment. One may draw the status vector
with its true law and then draw the normalized blocks
conditionally. Work only on keys of positive mass.

Use the message draw of
[Status §5.1](Uniform2754WorkerThreeStatus.md#51-the-two-draws-in-place-of-y)
with this failure mask and the common argument carry.
At usable k this is the fibre table and option table
with the actual decoder, independent of the other
remaining sources. It supplies **uniform** Y on M by
[`raw_ev`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterRawLaw.lean#L51-L56).
At other keys simply use uniform Y when no reader is
required. These choices do not constrain the values of
the independent starts r. All comparisons with the
actual options below use the support identity there.

### 2.2 One independent reduction at every deep location

Use `λ=(p,j,i,e)` for a location in the deep set.
In the following order, prescribe one packet at every
location and give it a uniform independent full word.
The first row of the table is a seed call. All other
rows refer to locations already processed, starting
at j=45 and descending in both j and e.

| Location | Ordered operands | Retained part Uλ |
|---|---|---|
| `(45,i,35)` | σ and zero | Low 128 bits |
| `(45,i,34)` | Degree 35 and zero | W |
| Other e below the cap | Degree e+1 and zero | C |
| Cap at j below 45 | Both zeros from row j+1 | C |

Here and below “both zeros” means the two **degree-zero
values** in left to right order, at the children
`2i mod 2049` and `(2i+1) mod 2049`. In a unary the
next degree is at the same site. The definitions of
[`terminal` and `down`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L38-L62)
and [`layer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L69-L83)
give just these operands. The encoded one-block integer is

    231 + p·2^8 + (1+(4096j+i)·64+e)·2^72 + y·2^254 + x·2^383.     (1)

At our ranges the fields for p, j, i and e+1 are
disjoint and recover the location. The operand
fields recover x and y in full. At **fixed** p the
only inputs from a later row are children in range
by Opening grant §3. Hence each step prescribes
a coordinate in a new disjoint set. Give independent
uniform words to all remaining deep cells.

For fixed σ this procedure gives the original
uniform table there. Indeed for any specified full
table, compute the successive operands by its earlier
answers. Each requested full word has one required
value, and each other cell also has one required
value. The probability is `(2^−256)^N` for N cells
in all, independent of the specified table. This
also proves the assertion conditional on the earlier
independent sources. By (1) and
[Lower descent §5.1](Uniform2754WorkerThreeLowerDescent.md#51-the-actual-array-and-which-entries-a-coupling-preserves)
these prescribed words give exactly the physical
array L and its row-two bank. The same array applies
to every successful visit at this p, even if the
captured locations change.

An equivalent way to draw these words will be useful.
Draw the Uλ independently with the indicated pushforward
laws. Separately prepare at each λ, for **every** possible
retained value u, an independent uniform word Dλ(u)
in its fibre. Use Dλ(Uλ) at the prescribed packet.
For a given full word w the two probabilities multiply
to `2^−256`, by cancelling the size of its fibre. In
particular, given all prepared functions, the Uλ
still have their product law. No prepared function
is indexed in the service by a value before that
value becomes available.

### 2.3 Return to the physical bank

At each p use the 8n zeros of row two in the restricted
change of base from Physical menu §2.1. Use the same
status, active or inactive record, variable labels x
and prepared words of that note. These normalized data
were drawn independently of all Uλ and α,σ at fixed k.
Their placement changes with the row-two bank. The
identity of the five **possible** genuine quarter
packets per site in that bank is by nonce, even if
only some are prescribed on the active record.

At fixed bank this is the inverse permutation and
conditional sampling of Physical menu §3. In particular
the conditional distributions on normalized Bₚ are
unchanged when a Uλ is varied. On averaging over s
each placed block has its full independent uniform law
conditional on the bank and higher data. Thus this
construction, including M and the two placements in
§2.1, gives the original installed experiment before
any filtering.

Now fix all these sources except the unused deep and
owner words. Draw one free word per cell of the union
N of the deep complement of the prescriptions and the
free sets in Physical menu §3. Use **physical** addresses.
At fixed sources N is determined, and its words are
independent uniform even after conditioning on k. They
will be moved together in §3.3. We may include additional
disjoint free sets with these same properties.

## 3. A service that can run before the tests

### 3.1 History and permitted values

Use the internal channel of
[Lookup §§3–4](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action),
on a raw tree containing the verifier continuation.
Recover the earlier options and tickets from the
pre-step history. At each past sign use the
two projections of `dec` there. On an ask use its
earlier history. At a sign extend the helper sets
by **the currently processed lookup** before preparing
the payload. Use all valid routed tickets including
at inactive places, with the conventions of
[Lookup §7](Uniform2754WorkerThreeLookup.md#7-the-actual-choice-of-release-sets).
At each p compute 𝒞 on its set. It is empty on the
empty set and grows along every serviced history.

Let the service read Uλ only for λ in 𝒞 and read
the selected x only as in Physical menu §4. Use this
rule even on histories that will contribute nothing
to the comparison. Never give it α, σ, any word
on N, the result of an observer test or a later
tape word. In particular it cannot use the numerical
physical bank in place of unreleased row-two values.
The symbolic records from §§2.2–2.3 suffice.

On an actual sign transition the decoder gets the
opening as its argument, with salt and digest when
present. There is no separate read of r. On a
framed ask use the current frame and option with
the fixed fibre table, exactly as in Lookup. Use the
public cache on repeats. The first-read conventions
below are for public asks, including the verifier,
at tape step s. A private signing computation does
not populate that cache.

### 3.2 Unframed first reads

For the deep set and both families in §2.1 use the
following deterministic rules.

* At a deep seed location always return d(s).
* At any other deep location take the **required**
  input locations in the table of §2.2. If any is
  missing from 𝒞, return d(s) unconditionally. When
  all are present, compute the two genuine operands,
  including the unary zero where required. Compare
  both to the submitted ones. On equality return
  Dλ(Uλ), otherwise d(s). On the equality branch the
  output location λ itself belongs to 𝒞, by downward
  closure or by the join rule. This includes the
  transition from 35 to 34.
* At every address of either of the two placement
  **forms**, allowing all candidate seed limbs, use
  the background word at that public address. Never
  compare the candidate limbs to sk.

Use Physical menu §4 for **all** Bₚ. In particular
on a quarter pair at any of the 4n sites the
missing-child rule is the same as on the deep pairs,
including on the inactive branch. With both children
given, use the index and full operands to retrieve
a prescribed word when present. Its selected variable,
if needed, belongs to the available set by the
quarter join. Other first reads there receive d(s).

At remaining ordinary addresses use their background.
A replacement for the higher part of this rule is
allowed under §§3.3 and 4.1. Use any fixed total
conventions outside the finite domain if needed,
enlarging that domain beforehand to contain all
requests of the underlying computation for every
choice of replies. Extra internal requests, when
used, have their own rules.

### 3.3 One move of the free words

With N fixed as in §2.3, the request and its public
first-use flag are determined by the fixed sources
and the strict tape prefix. At each first public
read in N exchange its word with d(s), using the
**original service** to decide the path. No other
words move. This is the permutation of
[Replay law §6](Uniform2754WorkerThreeReplayLaw.md#6-a-fresh-public-word-at-a-previously-unexamined-packet)
on the entire union. For the inverse, recover the
old tape in increasing order. The recovered prefix
decides the next exchange and hence which new word
equals the old tape entry. The first-use rule
prevents two exchanges at the same address. This
also recovers all old free words. Thus the destination
has the law of §2.3, and its actual prescriptions,
arrays and normalized records are unchanged.

Each free read was answered by d(s), now the
destination word. Every prescribed deep or quarter
packet at which the operands were available also
agrees in full. At a genuine seed address or a
prescribed packet skipped because of an unavailable
input, use the input events below. Use Physical menu
§4.3 for every remaining Bₚ. A repeated public
answer agrees whenever its first answer did. Nothing
here asserts agreement at a later actual step after
the public histories separate.

## 4. Paying the lower tests

### 4.1 The input observer

Test only first public reads. At a deep call other
than a seed, or at a quarter pair in the 4n sites,
choose the first required input missing from 𝒞,
left before right. Use the unary's one required
input even on a packet with nonzero spare operand.
With no such choice the test is absent. Otherwise
observe equality of the submitted operand in that
slot with the required Uλ. Compare all 129 bits,
with zero extension where needed. For a deep seed
call compare its first operand to σ, and on the two
forms in §2.1 compare the submitted seed limbs to σ
or α as appropriate. These last tests are always
live at those first reads.

A skipped genuine packet forces the indicated input
event. In particular at a quarter this holds for
**any** nonce, whether or not its word was prescribed,
and at a deep seed call equality also requires a zero
second operand. Testing the first operand alone there
is a valid enlargement.

Here is the bound on this observer. At a fixed step s,
denote its event by Iₛ and let gₛ be zero if absent,
and otherwise m, v or f according as the chosen
variable has law C, W or uniform on 128 bits. Then

    Pr[Iₛ | k] ≤ E[gₛ | k].                                      (2)

To prove it, integrate out N, whose words the service
never reads. Fix all other independent sources except
one Uλ, including the entire tape, all prepared
functions, the options and the normalized records.
The support of this remaining draw is unchanged by
these choices. If λ is chosen in any such run,
monotonicity puts λ outside 𝒞 throughout the preceding
prefix, including the grants for earlier signs. In
that run replacing Uλ by any other supported value
preserves the history up to this step.

Indeed the induction starts at the same raw tree.
The fixed public key and its argument token use no
deep values. A read sees the same available inputs,
unconditionally skips when required, and accesses
the same prepared word if any. This also applies
to a quarter pair when λ is a row-two zero. At an
issue the same lookup gives the same extended 𝒞,
and the rule of §5 does not read Uλ. Any higher rule
used here must have this same invariance. Caches
and branches therefore agree. No output test,
including one targeting Uλ, is used as an answer
or stop rule. In particular there is no need to
keep the *physical addresses* of future prescriptions
fixed in this induction.

Thus if λ can be chosen, it is chosen against one
fixed candidate on the whole fibre. Its maximum
atom is m, v or f by
[Reader fees §5](Uniform2754WorkerThreeReaderFees.md#5-exact-rates).
For α and σ use the same argument with no release
at all. The background responses do not test the
seed, and the coefficient array, deep Uλ including
the seed **replies**, r and the lookup data are
independent of these halves at fixed k. This matters
for σ which occurs in more than one request family.
Each location or seed hence contributes at most
its maximum atom times the probability it is chosen.
The choices at s are disjoint, proving (2).

The proof for middle inputs in Physical menu §4.2
also still applies. Fix the Uλ when varying a
selected x. All new rules use x only with that
release, and the Uλ are independent of x at fixed
record. The choices between input tests here and
there are mutually exclusive by the address fields.

### 4.2 Output tests on the same steps

At a first deep **nonseed** read in N observe
whether the prescribed retained output is obtained
by projecting d(s) at the same location. No other
deep read uses an output test. At a first quarter
read in N of an active block keep the output test
of Physical menu §5.1. Here are all the rates needed
for the new cases, using the output degree e.

| Request | Maximum gₛ | Maximum probability of the output test |
|---|---:|---:|
| Either seed form or deep degree 35 | f | 0 |
| Quarter pair or ordinary deep step | m | m |
| `(j,e)=(45,33)` | v | m |
| `(j,e)=(45,34)` | f | v |

The test may use membership in N as an observer
because the source data determine N before the
tape. At that fixed choice the target is also fixed
before d(s), which is uniform given its strict
prefix. All these queries are unframed. Thus each
row satisfies `0≤gₛ≤f` and the sum of the two bounds
is at most c. The fourth row uses W essentially.

For precision about the two means, first fix the
nonreader data including the labels themselves.
The channel and observer then have the form in
[Reader fees §§1–2](Uniform2754WorkerThreeReaderFees.md#1-statement).
At length s the only tape read by an answer is d(s).
All grants can be recomputed from the earlier
encoded history and the current ticket. The only
dependence of a channel field on the fibre table
is its indicated framed reply. These facts hold
also for unreachable histories, by using the same
syntactic rules and total defaults. Thus the
`Safe`, `Timed` and `Public` arguments of
[Lookup §§3–5](Uniform2754WorkerThreeLookup.md#3-recording-a-lookup-without-adding-an-action)
apply, with no change to the lifetime. All fixed
data can be represented in a single finite coin
space as in [Status §6.3](Uniform2754WorkerThreeStatus.md#63-one-coin-type-for-both-branches-and-every-key),
using default fillings outside the applicable
branches. For a given k these extra choices precede
the fibre, option, start and tape draws.

On averaging over those choices, sum (2) over steps
and use the middle estimate of Physical menu. The
mean number of the indicated input events is at
most the mean of their **actual live fees**. The
indicator of the union of all output tests and the
digest signal is the other term of the reward,
taken once. For example, on any event E on this
experiment, its part where at least one of these
inputs, outputs or the signal occurs has probability
at most the mean reward. This follows by dropping E,
using the input counts and keeping that union
indicator intact. This is the direction that allows
one to use the result on a kept win. It does not
replace the input law in (2) by a law conditioned
on E.

## 5. The payload at an issue

### 5.1 A rule on every history

Use the message and current lookup in §3.1. On
absence, invalid decoding, an inactive place or
missing required higher data, use the absent
original option. On a valid active ticket at p,
read the owner, turns and cuts from its digest
by [Opening grant §1](Uniform2754WorkerThreeOpeningGrant.md#1-which-ticket-is-being-read).
Let the *higher* records for p be the four returned
HT trees and the paths at its four leaves, with the
chosen links, tips, sibling values and the accepted
digits of the draws **for** layers 1, 2 and 3. Use
the records of a reached owner launch as in Changing
the base §3. Include the relevant upper column
values. A rule restricting access to those values
need only allow the cuts used below, at this lookup.
The accepted digits **for** layer zero come from the
owner search Rₚ.

Fill the following unsigned fields. The quoted
indices are inclusive.

| Fields | Values |
|---|---|
| 0 | Salt in the lookup |
| 1 | U at the active row-45 site and degree `13+D₄₆` |
| 2, 3 | Opposite selected half and quarter at `D₀,D₁` |
| 4–47 | U at the opposite site of each j from 2 through 45, at `Dⱼ` |
| 48–133 | The 86 upper cuts below |
| `134+l` for `0≤l≤3` | Selected tip nonce at layer l |
| 138 | Selected quarter nonce along the two turns |
| 139 | Opposite top quotient |
| `140+l` for `0≤l≤3` | Quotient of opposite tip value by the carry modulus at l |
| 144–179 | The 36 ordinary quotients below |

For 1 and 4–47 use §2.2 at the primitive sends in
the extended 𝒞. For 2 and 3 use the new x grants
of [Physical menu §5.2](Uniform2754WorkerThreePhysicalMenu.md#52-the-ordered-pair-and-all-the-way-to-row-two),
using the fixed half zero at cut zero. The quarter
nonce is part of the selected record.

For layer l take its fields starting at
`48,69,91,112` respectively and go in column order
for `21,22,21,22` columns. With the forward values
numbered starting from the initial value at zero,
read step `w−1−digit`, using w respectively
`54,43,54,43`, except 42 in the first column of
HT3. Use the **full** label including bit 128.
The paths give the nonces and special quotients by
[Signer slots §4.2](Uniform2754WorkerThreeSignerSlots.md#42-three-kinds-of-write).
For the ordinary quotients, start the cursor at 180.
Take the five paths in order HT3 through HT0 then
owner, each downwards. At every ordinary sibling
decrement the cursor and use that field. Use the
modulus and the two quotient formulas there, with
the short profiles of §4.3 of that note. Thus for
the two profile bits a,b the five counts are

    7−b, 8, 9−a, 8, 4+a+b.

In particular F144 through F(143+d) are the owner
part, where `d=4+a+b`. They use the actual selected
owner tree of Rₚ. All other ordinary quotients use
the higher records.

Use the unsigned field bounds, profile and split
pack of [Signer slots §6](Uniform2754WorkerThreeSignerSlots.md#6-the-final-pack-test).
On a failed range or pack check return absence.
Otherwise return the present packed bytes. In all
cases encode the option with the lookup for the
internal continuation of Lookup §3. This is a rule
on the reader arguments. No call to the actual
signer, no inspection of its success and no test of
the destination table are part of the rule.

### 5.2 Agreement, including before a later failed sign

Suppose an actual prefix and this reader reach the
same sign on the same message, with the same earlier
framed and sign transitions. Use the starts r,
the supported options of §2.1, the common argument
token of the chosen top pair, and a usable k.
Suppose the actual sign issues and the final place p
is active. The higher data required in §5.1 must be
available under the chosen higher rule. With the
full higher data of §2.1 this is automatic.

Indeed take just this successful invocation in
[Issue log §§4–5](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask).
Each completed miss including a miss before retry
has its failed address, and each higher success is
outside the corresponding failure set. This follows
for the higher levels by Changing the base §3 and
for the owner by §4 there with the physical bit.
The argument also applies to the bitmap skips,
which refer to actual earlier higher misses. The
decoder on each scanned answer therefore has the
values of [Issue log (8)](Uniform2754WorkerThreeIssueLog.md#52-identification-at-issue)
at the first present lookup, with all earlier
positions absent. Here is the local version
of the walk argument in §5.3 there. For this message
alone there is a first present position below
`2^25`, within the posted `2^26` attempts. Its
first touch used an untouched cache at that message,
even if the touch was a framed ask. By the cache
invariant the chosen opening at a later touch is
the same. When the sign is itself the first touch,
apply the same walk at once. Other messages need
no present position for this argument. Thus the
current lookup is exactly the salt and digest of
the last paid visit.

The higher records agree through that visit by
[Signer visit §6.1](Uniform2754WorkerThreeSignerVisit.md#61-two-occurrences-of-an-address)
and the choice over extensions. Physical menu §3
gives the actual successful Rₚ at the destination,
and its chosen digits were supplied at the same
higher carry tₚ. The genuine lower operands and
all their cuts now agree by §2.2 and
[Lower inputs §5](Uniform2754WorkerThreeLowerInputs.md#5-exactly-what-the-opening-sends).
The upper cuts and the other fields agree by the
last-writer calculation of
[Signer visit §5.2](Uniform2754WorkerThreeSignerVisit.md#52-the-only-issuing-branch).
In particular a previous retry did not supply a
spare limb. The pack succeeds and the delivered
option has the same 2,752 bytes. The continuation
and the additional processed ticket hence agree.

These arguments use that the key and argument
token used by the reader agree with the ones for
the actual prefix. On the retained paths this
comes from the common top and `All`. For the prefix
statement one can impose that agreement directly,
including the argument token for **every** place
tested by a sign scan. The successful invocations
and their earlier paid visits still witness all
the needed extension choices. No assertion that
a later sign issues or that unused messages will
sign is needed. This distinction permits comparison
through the public prefix before the first launch
of a specified owner search.

## 6. Consequence for verification

Take the actual submitted digest g and successful
verification of Lower descent §1, synchronized
through its public reads with this service. Include
the verifier in the tape budget. Assume the
verification place p is active, and that its
submitted HT0 draw decodes to the accepted word
of Rₚ at tₚ. Suppose none of the input or output
tests of §§3–4 or Physical menu occurs. Take the
processed sign history for the final helpers, with
digest core b, and the same valid ticket reading
as in Lookup §7.

First apply Physical menu §5.2. The ordered
owner operands, quotients, lower nonce, F2 and F3
are genuine. Both ordered zeros at the entry to
the deep rows are genuine and their locations
are in the final 𝒞. For a deep step with genuine
retained output, return to its **first public read**.
Its packet cannot be free because then the output
test would have hit. Thus it is the prescribed
packet at its location, with all operands fixed by
(1). Any required location missing there would
have given the input event in §4.1. Consequently
every required location belongs to that earlier
𝒞 and hence to the final one.

This is precisely the step needed in
[Lower descent §5.3](Uniform2754WorkerThreeLowerDescent.md#53-induction-and-the-two-exceptional-cuts).
At a mate with zero cut use the entry assertion.
At each positive cut undo one step at a time,
and at an active pair take both child zeros.
The last row crosses degree 33 to W if the cut
is at least 34 and crosses 34 to the 128-bit
reply only if it is 35. No verifier call crosses
from that reply to σ. We obtain the genuine F1
and F4–F47 and the required membership tests.
The only omitted membership is still the allowed
zero cut at row 0. By
[Opening grant §4](Uniform2754WorkerThreeOpeningGrant.md#4-exact-correspondence-with-the-event)
and the prefix helper identity this gives
[`Scan2754P.event`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPEvent.lean#L40-L46)
at `Π,b.sd,g`.

If the same message and salt are signed, the
common frame supplies the same digest, and the
same ticket therefore selects exactly the lower
fields of §5.1, including the owner quotients.
This supplies the lower part of
[Issue log §6.1](Uniform2754WorkerThreeIssueLog.md#61-terminal-implication).
That application still needs the upper operands,
cuts and nonce identifications, the argument
mark and the four clear address tests. Nothing
in the lower calculation equates the submitted
place with a previously issued one.

## 7. Checks

Run `python3 -IB scripts/Uniform2754WorkerThreeDeepRead.py`
from this directory. The [program](scripts/Uniform2754WorkerThreeDeepRead.py)
uses only integer and rational arithmetic. It checks
(1) with both 129-bit operand fields full at each
location and at the upper packing boundary for p,
independently of the tested width. It checks all
child bounds, counts the five deep call classes
and compares their total with Lower inputs §2.4.

| Owners | Ordinary unary excluding degrees 33–35 of row 45 | Pairs | Each of the three exceptional degrees | Total |
|---:|---:|---:|---:|---:|
| 16 | 692166 | 81830 | 2049 | 780143 |
| 32 | 704076 | 83751 | 2049 | 793974 |
| 64 | 715602 | 85544 | 2049 | 807293 |

It also checks the four price pairs, the four
profiles of 180 field indices, and all 165 triples
with `a≤11, b≤13, a+b+c=22` in naturals. These
are the `GuardWord` entries of [Opening grant §3](Uniform2754WorkerThreeOpeningGrant.md#3-a-finite-closure-at-a-single-place).
Here a and b are digits, distinct from the profile
bits of §5.1, and c is the third digit, distinct
from the price of §1. Of these triples,
two take the active terminal cut 34 and one takes
35. These checks cover arithmetic and ranges. The
law of the arrays, the reader proof and the
machine implications above are paper arguments.
