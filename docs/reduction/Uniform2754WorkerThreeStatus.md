# From installed tables to kept wins at a fixed owner mask

Unrefereed paper proof for the 2,752-byte images, at K = 5713.
Lean source links are at
`a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use [Issue log](Uniform2754WorkerThreeIssueLog.md) for the
all-message test, the call floor and the actual signing log.
Use [Adjusted payment](Uniform2754WorkerThreeAdjusted.md)
for the fee and the event remaining after trimming.

## 1. Statement

Here is a version of that comparison in which the failure sets
**may depend on the success of the owner searches**. Those
searches use the very table required by the menu argument.
A fresh, independent table after fixing their success bits
would in general give the wrong law.

Take the installed experiment of Issue log §1, including its
indicator of `All`. Fix the submission s, player and Q there.
Write `q=Q−2` and work in the branch `3≤Q≤2^127+2`.
We construct a law `keys` and a function `amount` with

    E_sk b(sk) = E_keys amount,                                  (1)

where b(sk) is the installed probability in (2) there. The
right side includes all counted wins on tables passing `All`,
with original mass. At every usable key k we obtain

    amount k = mean of the kept reward on Sₖ,                     (2)
    amount k ≤ [price k]₊ + [residual k]₊.                        (3)

Here [y]₊ means `ENNReal.ofReal (y : ℝ)`. Sₖ is a **nonempty**
class of menu tables with the same exterior and the same vector
of owner status bits. The price is exactly the main or rare
cost of [`Comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPAveraged.lean#L65-L86),
with a common finite coin type. For strong keys (3) holds for
every allowed lifetime and row. On the other usable keys take
lifetime `2^40` and any row. Use the same coin law and driver
at a given key for all these choices.
The residual is the probability of a moved, kept win on a
source with no guessing row, no tag and an alive run. It is
independent of the price row. One can subtract a further
nonnegative overlap term before casting.

We prove the `valid` field, the observed-to-kept equality and
the reduction (3). They hold for **any** choices of the
network data in §3 and failure sets indexed by the resulting
key. In particular these steps need neither agreement of the
network responses with the machine nor an estimate on dirty
or stopped searches. Those questions enter in bounding the
residual. No assumption of fresh unused answers conditional
on `All`, a win or the mask is made.

We use two intermediate Lean statements in a new order. Use
[`Trial.exact_billing`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterSavings.lean#L36-L60)
before it is summed over classes, and
[`Engine.reader_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterQuote.lean#L40-L55)
before averaging the engine over all tables. The middle of
this note proves that the two steps can use the **same**
class law. This replaces the full uniform table means of
[`AdjustedEnvironmentP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedComparisonP.lean#L70-L83)
and [`Family.pays`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterFamilyCost.lean#L33-L41).
It gives the input of `Comparison` directly. It does not
assert an instance of those two statements with a changed
meaning for `counting Table`.

## 2. Separate the coordinates on the installed draw

### 2.1 Four disjoint sets

Take the common D of Issue log §1, including **all** one-block
queries. Identify a [cell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportTable.lean#L56-L62)
c in `Fin (2^512)` with the
[query](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Oracle.lean#L23-L35)
`⟨0,BitVec.ofFin c⟩`. This bijection uses the length field of
the query. The [address](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverService.lean#L25-L33)
of any longer query is the sentinel `2^512`. For the one-block
case read little-endian words by [`query_word`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29Query.lean#L65-L78).

Fix the secret sk and use its actual high 128 bits for the
coefficient seed σ. These are the words at 16,24 by
[the input loads](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/SignEntry2752.lean#L39-L58)
and [the HT groups](Uniform2754WorkerThreeUpperInputs.md#22-groups-of-leaves).
Take the layout and raw coefficient table ρ of
[`installedDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransfer.lean#L130-L153).
The following sets of queries in D are disjoint.

| Set | Queries | Bits of word zero |
|---|---|---|
| C | `request σ j`, all installed indices j | low byte 1 |
| A | `seed zₘ` for each message m | equals 2 |
| M | `msg x m` for each salt x and message m | equals 3 |
| L | every cell c satisfying `LocalKey c` | low byte 231 or low 16 bits 1280 |

In A, zₘ is the initial state for signing sk,m.

* For C use [the header and distinctness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754ImagesAddress.lean#L6-L42).
  The length is one by [the PRF format](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29TreePackets.lean#L24-L32).
* For A use [`block` and `seed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HonestSaltWire.lean#L16-L31).
  Words 1 and 2 are the low half of sk. Words 3 to 6 are the
  four little-endian limbs of the loaded m at 48 through 72.
  Equality of two seed requests gives equality of these four
  words, hence equality of m by packing. The addresses are
  therefore indexed bijectively by messages at this sk.
* For M use [the words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29MessageWords.lean#L11-L20)
  and [`msg_inj`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L14-L38). In particular M
  includes every framed query by [`frame_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L39-L57).
* For L use the [definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportIndependent.lean#L9-L13)
  and [the two tags](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomSelectors.lean#L30-L36).
  This takes the whole declared region, including all
  [ring](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L9-L29) and
  [owner-root](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsAddress.lean#L58-L81)
  addresses, regardless of which are ever visited.

### 2.2 The exterior and the remaining product

Use the original installation, without any optional refresh.
Conditional on sk and ρ, the entries on C are the installed
values by [`install`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754ImagesFill.lean#L10-L25)
and `Fair.fill_at`. Every other entry is unchanged by
[`untouched`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754ImagesFill.lean#L27-L33). The input to installation
is independent uniform on D. Discard its old entries on C.
All other coordinates are independent uniform with no
conditioning on the run.

For each reply on A split its integer into `2^92 aₘ + rₘ`
with `aₘ < 2^164` and `0≤rₘ<2^92`. This is a bijection.
Consequently the low parts form the independent uniform
`Starts` r, exactly by [`start`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L61-L69).
Retain the high parts. For M arrange the full answers as
`Y : Rows` with `Y m x = H(msg x m).toFin`. The
[coordinate equivalence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterFrames.lean#L27-L38)
gives the uniform law on Rows.

Also draw the player's tape tp as in
[Machine §4](Uniform2754WorkerThreeMachine.md#4-same-q-including-the-final-verifier).
Use [`withCoins`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnCoins.lean#L15-L48) with a single
upper bound on the counted computation's coin use, separately
valid for every sk. These coins may be drawn even when
`All` fails, since that branch contributes zero. The test
consumes none of them. Although the tape is a function on an
infinite type, [`TS`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnRandom.lean#L254-L257) has finite support.
It samples finite choices at a finite list of indices and
uses a fixed default elsewhere.

Write e for sk, the installed layout and ρ, the entries on
`D ∖ (C ∪ A ∪ M ∪ L)`, the high parts a, and tp.
Conditional on e, the remaining draws are exactly

    r uniform on Starts,    Y uniform on Rows,
    U uniform on surroundings Rₑ,                                (4)

independently. Here Rₑ is a [Table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportSum.lean#L9-L11)
of 256-bit answers in finite-integer form. On one-block
cells outside A,M,L use the specified exterior answers,
including the values on C. Fill A,M,L with zeros in Rₑ.
[`surroundings`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportEnvironment.lean#L9-L15) fixes every
nonlocal coordinate to that of Rₑ and leaves L completely
free. Restriction to L is a bijection onto all assignments
there. This proves (4), including the exact normalizing
factor, by splitting the uniform table on D.

Define `Hₑ(U,r,Y)` by using U on L, `2^92 aₘ + rₘ` on A,
Y on M and the installed exterior on the rest of D. Convert
answers back to bit vectors. Use `extend D ∅` off D.
This formula defines an oracle even for U outside the set
in (4). The zeros in Rₑ at A,M are placeholders. A player
read at either kind of address receives the reconstructed
value in the physical run. In particular removing the high
bits of the seed replies from the physical oracle would
be invalid.

### 2.3 The public key and carry are fixed before the menu

At fixed e, among the choices in (4) satisfying `All` the
ordered top pair and the public key are constant. To prove
this take two such tables and use the signer on the zero
message. By [Signer visit §§1–2](Uniform2754WorkerThreeSignerVisit.md#2-a-common-top-and-the-key)
each has a successful top search with the same tree requests
as its own key generation. Until returning from HT3, the
two signer runs agree by induction on instructions. They start
with identical states, and every HASH in that interval lies
outside A,M,L. Indeed for the groups the low byte is 1. For
the upper chains the low twelve bits are zero. For tips, second
tip calls if present, and joins they are 256, 2304 and 512
respectively, by [Upper inputs](Uniform2754WorkerThreeUpperInputs.md)
and [Selection §3](Uniform2754WorkerThreeSelection.md).
None can be a ring or owner-root cell. Thus the induction
identifies the selected operands **in order**. The last three
[key requests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/KeygenRootPackets.lean#L19-L56)
have headers `0x80003200,0x80003a00,0x280003a00`. Their low
twelve bits are 512,2560,2560. They too have equal replies
in order, proving equality of pk.

If such a table exists take this pair and pk, with the mark
function τ of [Issue log §4](Uniform2754WorkerThreeIssueLog.md#4-a-compatible-failure-mask).
Otherwise take zeros. This defines them from e, without
testing any sampled U,r,Y in the subsequent means. In the
latter case every kept reward in this exterior is zero.
The choice produces no public event or extra call.

## 3. Partition by the success bits before choosing the services

### 3.1 The status and the key

For every [place](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754CallsUpper.lean#L10-L12) p in `Fin (2^40)`
choose a width m, a key a in `Fin (2^256)`, a policy and a
fuel n. They can depend on e and p. For the physical
interpretation take a to be `sk.toFin`. For the types of
these fields see [`Spec`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSpec.lean#L33-L54).
Make these choices **before** drawing the remaining
coordinates in (4). In particular they may not be chosen
from the bits they will determine.

Define the vector Bₑ(U) by

    Bₑ(U)(p)  ↔  ∃ out, Success m p a policy U n out.

Here [`Success`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverLaw.lean#L12-L39) requires a returned cursor
and a [winner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRun.lean#L14-L35) there. This is a fixed
mathematical test on U. For example a blocked extension
or a failed `Clean` test can give `none` in
[`drive`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportInterleave.lean#L33-L46). We have not identified
this bit with an actual machine return.

Let `Aₑ = surroundings Rₑ`, distinct from the seed request
set A of §2.1, and put

    S(e,b) = { U ∈ Aₑ | Bₑ(U) = b }.

Use as the key type pairs `k = (e,b)` restricted to pairs
with `Sₖ = S(e,b)` nonempty. The law `keys` draws e as in §2,
draws a uniform U₀ in Aₑ and returns `(e,Bₑ(U₀))`, forgetting
U₀. Thus at e it gives b weight `#S(e,b)/#Aₑ`. For the
continuation take T uniform on Sₖ, with r and Y as in (4)
independently of T and of each other. Indeed every T in
the original class receives weight

    (#Sₖ / #Aₑ) · (1 / #Sₖ) = 1 / #Aₑ.

This identity also proves the law using just a finite sum,
without choosing a conditional probability on a null event.
For a `ProbComp` implementation draw e by the original
finite experiment, projecting out the discarded coordinates.
For U₀ draw independent uniform answers on L and assemble
with Rₑ. Its membership supplies the witness for the subtype.
Aₑ contains Rₑ. The choice of subtype gives a nonempty class
even for keys at which the comparison is required pointwise
but which have zero weight.

Write `pg = machinePrograms s` as in
[Contest](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L46-L50). For a hash H let `Winₑ(H)`
mean that the following pair has first component true and
second component at most Q.

    execute H tp (count (after pg sk player) 0) 0

This uses [the compiler order of arguments](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverExact.lean#L12-L24).
Expanding `resolve` gives [the game](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalGame21.lean#L15-L24)
with the other argument order. In particular failure to obtain
a key or forgery gives false and the successful branch retains
the log and final check. Define

    amount k = Pr_{T∈Sₖ,r,Y}[All(sk,H) ∧ Winₑ(H)],
    H = Hₑ(T,r,Y).                                                (5)

The cancellation above and §2 give (1) including the actual
counter. There is no normalization by the mass of `All`
or by the mass of usable keys. Equation (5) gives the unit
bound even for unusable keys.

### 3.2 A network for each k

Choose the rest of the [`Network`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterNetwork.lean#L33-L60)
data once at k. Its sizes are `s.sizes`. The programs, player,
tape and public key of its `Common` are pg, the actual player,
tp and the pk of §2.3. Set `ss p` to have the four fields of
§3.1. The route, responses, visits, lists, source functions
and fallback data can be chosen at k but must have their
declared types. Call this network Nₖ. This allows dependence
on **every** bit of b. It does not reveal the underlying
realization of T. In particular none of these choices can use
the particular r or Y about to be drawn.

For any fibre table i of §5 use

    v = Fresh.adapter Nₖ i,     x = Dispatch.fixed Q v.

[The adapter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalDispatch.lean#L44-L60)
[substitutes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalControl.lean#L34-L40) the
[sampled digest replies](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalSampled.lean#L47-L54).
It preserves the four fields and `Common`. By
[`fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterRecord.lean#L33-L38) we have
`x.applyAt U = v` at **every** U.

Unfold [`seen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterStamp.lean#L34-L42),
[`actualMask`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceActual.lean#L64-L70),
[`bits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceFamily.lean#L39-L44),
[`good`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverConserve.lean#L37-L43) and
[`successes`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverGlobal.lean#L13-L20). The outcome at p
depends on the four chosen fields at p through `Success`,
with no dependence on any other field. Therefore for
every U and every budget,

    v.seen budget U = Bₑ(U),       x.status Rₑ U = Bₑ(U).

By [the chunk definition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceCover.lean#L32-L36),
[`sliceGood`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceNormalized.lean#L34-L40)
and [`exact_mask`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterDispatch.lean#L33-L56),

    Sₖ = chunk x.status Rₑ b
       = accepted Rₑ (v.observed Q G r h) (v.cells G r h) b        (6)

for any game G, starts r and option table h. In particular
we have a single set Sₖ **before** sampling i,r,h. Picking
a different fixed dispatch at another key causes no conflict.
At k we will use a record defined on all tables and bill
just the one class in (6).

## 4. What the conditioning preserves

### 4.1 Independent blocks at fixed exterior

Let `Lₚ` consist of the cells c with
[`positionOf c (widen p)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceAddress.lean#L33-L55).
These sets are contained in L. They are disjoint by
`unique` and injectivity of `widen`. Keep a separate block
for the rest of L, including any positions outside the
image of `widen`.

**Locality.** For U,V in Aₑ, agreement on Lₚ suffices for
equality of Bₑ at p. Here is the proof with the precise
scope of the agreement. Off L both tables equal Rₑ. Thus
[`base_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottom.lean#L92-L109),
[`known_upper`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomUpper.lean#L31-L37) and
[`known_use`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomUpper.lean#L66-L74)
give common base, upper answers and request. The control
is then common. Agreement on Lₚ gives `agreesAt p U V`,
so [`chain_eq` and `ret_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceAddress.lean#L84-L125)
give equality of chains and returns at every owner and
event for this layout. Apply `drive_ext` as in
[`actual_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceActual.lean#L45-L63).
This gives the same cursor result, after which the winner
test uses the same arguments. Hence the existential over
outputs is equal. This proof includes p = 0 without
requiring agreement on any extra cells that `owner` assigns
to 0 by default.

By (4), before observing b these blocks are independent
uniform tables at fixed e. As each bit is a function of its
own block,

* the bits are independent given e,
* Sₖ is the product of the blocks restricted to their
  specified bits, with the remaining block unrestricted,
* conditional on k, T has independent blocks uniform on
  these respective sets.

Indeed restriction and assembly are inverse bijections.
The class size is the product of the restricted sizes, so
normalization gives exactly the asserted product law. This
is consistent with [the diagonal mean](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceNormalized.lean#L58-L82).
Uniform on a restricted block can be very different from
uniform on all its entries.

### 4.2 A joint failure moment

Use the [place tuples](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29Masks.lean#L8-L11)
`t = (lf₀,lf₁,lf₂,lf₃)` in `S0 (Fin 512)`.
[Their physical packing](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits)
is

    p(t) = lf₀ + 2^9 lf₁ + 2^19 lf₂ + 2^28 lf₃ < 412 · 2^28.

This is a place as in §3 and is injective by successive
quotient and remainder with radices `512,1024,512`. For
any eligibility set Dₑ of tuples fixed before b, take

    (fail k).leaf = { t ∈ Dₑ | ¬b(p(t)) }.
    πₜ(e) = Pr_{U uniform in Aₑ}[¬Bₑ(U)(p(t))].

For each **set** J of tuples, §4.1 gives exactly

    Pr_keys[J ⊆ (fail k).leaf]
      = Eₑ [ 1[J ⊆ Dₑ] · ∏_{t∈J} πₜ(e) ].                          (7)

To see this, condition just on e. If one tuple is ineligible
the event is impossible. Otherwise each conjunct uses a
different block, so the probability is the product shown.
Average over e. Thus for this leaf choice
[`Laws.h0`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyMass.lean#L40-L47)
is equivalent to bounding the right side for each set of
110 tuples by `(2^19−1)^−110`, by
[`Joint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyTail.lean#L13-L15). A sufficient
condition is a common bound `πₜ(e) ≤ 1/(2^19−1)` on all
eligible tuples at each supported e. The weaker product
bound can also be used. **Marginal** bounds after averaging
over e would not justify multiplying them. There is no
numerical estimate on (7) here.

### 4.3 Compatibility of the upper bits

The other three [sets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyMass.lean#L12-L22)
can be chosen at e alone. Use the construction of
[Issue log §4.1](Uniform2754WorkerThreeIssueLog.md#41-existence-before-sampling-the-message-answers)
on HT2, HT1 and HT0, now ranging also over **all** the
local tables in Aₑ. In detail put a row, pair or triple in
its set if for some choice in (4) and some successful sign,
there is a completed zero at that address. Include all
earlier paid visits in that sign. These sets exclude every
completed one at those addresses.

For the exclusion, compare the two reached histories by
[Signer visit §6.1](Uniform2754WorkerThreeSignerVisit.md#61-two-occurrences-of-an-address).
At HT3 use the group, chain, tip and join headers in §2.3.
At each lower HT the common suffix fixes the needed
higher leaf and higher tree, hence the higher carry by
induction. The same four kinds of packets have the same low
tags as at HT3. The judge additionally uses low byte 4.
All are outside A,M,L and receive the same answers. Retry
state changes reachability, but every scratch value needed
for these decisions is initialized or comes from an earlier
common step. Thus the histories agree through the first
return. This comparison stops **before** the owner and
does not require equal local tables.

One possible Dₑ is the set of tuples clear of all three
upper sets at their addresses. A completed owner search
in a successful sign has reached three upper ones, so its
tuple is eligible. At every such owner, the further premise

    the completed return is one iff b(p(t))                       (8)

(for the zero and one outcomes) now gives compatibility of
the leaf set as well. This is a separate premise, required
also on earlier paid visits to a failed owner. Even if (8)
is established on a collection of runs, it does not identify
the contents of a selected path or its release time. The
comparison (1)–(3) will not use (8). It allows an arbitrary
function `fail` of k.

### 4.4 When an unread local answer is uniform

At fixed e one may compute all bits by deterministic adaptive
queries to the blocks. A full enumeration suffices for existence.
For a useful bound one needs an implementation with an
appropriately small or suitably distributed set of queries.
Keep its ordered transcript with the **full** answers, including
the tests needed to decide negative results. For a possible
finished transcript let F be the set of distinct queried cells.

All completions agreeing on F give this transcript. Induct on
the steps, using the common previous answers to fix the next
query or termination. Conversely this transcript forces every
answer on F. As e was fixed before b, its conditional law on
`L ∖ F` is therefore independent uniform. Adding b to this
transcript changes nothing since the transcript determines b.
Given only b one must average over the possible transcripts
with their conditional weights.

Consequently, if a further adaptive computation uses only e,
this transcript and independent coins, and learns extra local
answers by queries, each first visit outside the enlarged
record has uniform answer given the record **before** that
reply. This follows by the same prefix argument. For instance
with at most n such visits and at most a designated replies
out of `2^256` at each preceding record, the probability of
any of these hits is at most `n a / 2^256` by summing the
first-visit indicators. This inference requires the target
set to be fixed before the reply. A hidden dependency of
the target on that reply, a visit inside F, or selection
of records by `All` or a win invalidates the argument.
One may upper bound a restricted event by dropping the
restriction. No query count or specific target bound for
the physical sources is being assumed here.

## 5. Restore the message answers and keep the wins

### 5.1 The two draws in place of Y

Let Π be `point2752`, with `K = 5713`. At each k choose
the [input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPEvent.lean#L48-L52) uₖ with carry
given by τ of §2.3 on its first argument, ignoring the other
four. Use `pure false` for the other experiment, whose true
probability is zero. Write f for `fail k` and take

    dec = decoderP Π uₖ f.

For the rest of the comparison at k suppose f is usable.
Use exactly the two [usable branches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPOuterTierP.lean#L51-L63).

* If f is strong, G is `(postedMasked Π uₖ f h).game`
  with h the strong proof.
* Otherwise G is `Wide.Scan2754P.game Π (Wide.data z) uₖ`
  with z the usable proof.

In both cases `G.oth = pure false` by definition, and the
[decoder equalities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPOuterDecoderP.lean#L40-L56) give

    𝒮[accDist (config G)] = 𝒮[decodeLaw dec].                      (9)

The [configuration](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29External.lean#L34-L43) uses
[uniform starts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/RootEarlyExperiment.lean#L13-L17) and
length `2^26`. Thus tabulating its initial salt law independently
for each message gives exactly r in (4).

Independently draw [`i ∼ SF dec` and `h ∼ ST dec`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnDraws.lean#L17-L25).
Here i is a table of 256-bit replies indexed by a salt,
message and option. The option table h has independent
entries of law `decodeLaw dec`. Put

    Y(i,h) m x = (i ((x,m), h(x,m))).toFin.

This is [`combined`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterFrames.lean#L33-L38).
At fixed k,T,r apply [`raw_ev`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterRawLaw.lean#L28-L56)
to the nonnegative rational indicator in (5), viewed as a
function of Y. It gives **exactly** its uniform Y mean on
drawing i and h. There is no assumption on that function's
dependence on the rest of the table. The choice of dec may
use the status b since Y is still uniform at fixed k,T,r.
In particular one must not first condition Y on a successful
scan. On the support of the two draws,
[Issue log §5.1](Uniform2754WorkerThreeIssueLog.md#51-the-actual-answer-and-the-option-table)
also gives `h(x,m) = dec (H(msg x m))` for the reconstructed
oracle. This last assertion needs support. The following
record construction does not.

### 5.2 The validity input

For fixed k,r,i,h let x and v be as in §3.2 and put, on
**all** transport tables U,

    oracle U = Hₑ(U,r,Y(i,h)),
    keep U   ↔ U ∈ Sₖ ∧ All(sk,oracle U).

Then `x.wins sk oracle U` equals `Winₑ(oracle U)` directly
by [`success` and `wins`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L34-L63).
This uses the original player and the original full
counter, even though `v.observed` uses a capped player.

For any U with this win and `keep U` we give each field
of [`Valid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L39-L47).

* **Consistency.** Take any budget, any seen p, any query j
  in [`selectedRegion`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverVacant.lean#L15-L26)
  and any cell c with `addr j = c.val`.
  [`addresses`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTarget.lean#L64-L69)
  supplies a packet equal to c.val. Thus `local_packet`
  gives `LocalKey c`. The strict bound `c.val < 2^512`
  excludes the sentinel in §2.1, so j is the one-block
  query of c. The oracle there is exactly `BitVec.ofFin (U c)`
  by §2.2. This argument works even without the seen test.
* **Key.** By `All` and §2.3 the key run returns precisely
  `some v.c.pk`. U belongs to Aₑ because it belongs to Sₖ.
  The reconstruction is an instance of (4) even for a
  zero-weight draw of i,h, since it is a full Y of the right
  type.
* **Floor and low.** By [Issue log §3](Uniform2754WorkerThreeIssueLog.md#3-the-call-floor-on-every-table)
  the call counts on key generation and on every signing input
  are each at least 380724. Use 3 and 1 respectively. This
  invokes the paper argument for calls in addition to the
  block totals.

There is no assertion about the validity of an unkept table.
This proves the universal `valid` input to
[`adjustedRetained`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedFee.lean#L140-L158).
Take that retained object a. Let

    t = x.trial G r h (x.keptRecord G r h a).

By [the kept record](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L34-L82)
and [the trial](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterRecord.lean#L40-L60),
its reward at U is exactly the flag of the win and `keep U`.
Averaging on Sₖ and using §5.1 gives

    amount k = [ E_{T∈Sₖ,r,i,h} t.reward T ]₊.                    (10)

This proves (2). In the new mean only the **tested** table
must pass `All`. In particular a later reindexing must carry
the test with the reward. A test at the source of a move
would not be justified by this argument.

## 6. The bill on just this class

### 6.1 Move and trim at fixed k,r,i,h

Set `c = v.observed Q G r h`, `ss = v.cells G r h`.
Draw an independent tape `d ∼ fair q` of q complete
answers. For T in Sₖ put

    (W,d′) = Exchange.move (fun U => assignment c ss U q) (T,d).

By (6) and [`opened`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceOpen.lean#L65-L74) the
hypothesis [`OpenOn`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReindex.lean#L14-L24) holds.
Hence W belongs to Sₖ, with unchanged schedule. It is
[`dest c ss T d`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedFee.lean#L59-L80), coupled to
the source, and the unique such table for this T,d.
The [reindexing](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverReindex.lean#L25-L45) even gives

    (W,d′) uniform on Sₖ × Tape q                                 (11)

for T uniform on Sₖ. Apply it to the indicator of each output
pair and divide by the positive size of the product. It is
the **output** tape here. For instance at an assigned index
j the input d(j) is copied into W.

For this fixed record let λ and ν be the two flags

    λ = loss c ss d Network.baseTable T,
    ν = premium c ss Q T d (x.tag G r h).

By [Adjusted payment §1](Uniform2754WorkerThreeAdjusted.md#1-why-the-distinction-matters),
λ is one just when an active row has guesses at least one.
By [`premium`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterServiceSignal.lean#L36-L45), ν is one
just when the tag holds or the alive value differs from one.
Call a pair T,d clear if λ and ν are both zero.

The construction of `keptRecord.active` in §5.2 gives the
`SignalEvents` branch on the class (6). In detail a positive
reward is one and satisfies `Passed` by `valid` and
[`uncapped`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L45-L56).
For any coupled destination with reward one, the
[fee equals one](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedFee.lean#L121-L139), so the strict
fee premise for the outside and terminal fields cannot hold.
For reward zero it cannot hold by nonnegativity. This uses
no exclusion of a physical win. Apply
[`exact_billing`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterSavings.lean#L36-L60)
with Sₖ, Rₑ, b, v, constancy of `x.applyAt` and (6).
We obtain

    ∑_{T∈Sₖ} (t.reward T − t.actualSide T − t.due T) ≤ 0.          (12)

By [`keptRecord_actualSide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLinearity.lean#L164-L175)
the middle term `t.actualSide T` is the difference of the
[two tape means](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLinearity.lean#L133-L146).
Specifically, [`charged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedFee.lean#L91-L104)
is λ+ν. So [`gainOn`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLinearity.lean#L100-L111)
uses the moved reward exactly on clear pairs and is zero
otherwise. The [overlap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752AdjustedLinearity.lean#L57-L83)
is one just when both flags are one. Thus

    t.actualSide T =
      E_d (1[clear] · t.reward W − 1[λ=ν=1]).

Write Dₖ for the mean of `t.due T` over T,r,i,h, Rₖ for
the probability of clear and `t.reward W = 1` over T,r,i,h,d,
and Oₖ for the probability of `λ=ν=1` on that same draw.
Divide (12) by `#Sₖ` and average over r,i,h. This proves

    E_{T∈Sₖ,r,i,h} t.reward T ≤ Dₖ + Rₖ − Oₖ.                     (13)

All three terms are independent of a price row and lifetime.
They are ordinary finite rational means. The subtraction is
made here before any conversion to nonnegative extended reals.

### 6.2 Pay Dₖ pointwise in T

Fix an [allowed L](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnStopped.lean#L29-L33) and any row w.
Fix k,i,T, without fixing r,h. Put

    E = v.machine q T,
    m(r,h) = t.due T = v.due Q G r h (x.tag G r h) T.

The second equality is [`Trial.due`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterTrial.lean#L44-L50).
The [engine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterWired.lean#L60-L64) and
[driver](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterEngine.lean#L33-L46) are fixed at this
point. The tag is the network tag because x is fixed.
For **every** r,h, [`tagged`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterStamp.lean#L42-L52)
supplies the alarm at L, and
[`capped` and `payable`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterPayable.lean#L34-L50)
give safety at L and `E.invoice G T Q L r h (m(r,h))`.
Use [`reader_bound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterQuote.lean#L32-L55)
with this m, `dd = decodeLaw dec`, (9), and `G.oth = pure false`.
Its tabulated draws are exactly r and h by §5.1. Hence

    E_r E_h m(r,h) ≤ E_d E.perTape G T Q L w d.                    (14)

To remove the casts, m is nonnegative by `Network.nonnegative`
and `perTape` by `nonnegative_quote` in those same files.
The means are finite. Expand the casts on nonnegative sums
and use order reflection on nonnegative rationals. The
law of T was not used anywhere in (14).

### 6.3 One coin type for both branches and every key

Use `Msg = Message` and the common finite type

    C = (FibTab × Table) × Tape q.

At k take the product of the law of i, the law uniform on
Sₖ embedded in Table and `fair q`. This is a rational `Law C`.
Explicitly, for i use [`fibLaw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterFib.lean#L39-L47)
with the one-point exterior and constant decoder dec,
projecting away the point. Its equality on all indicators
identifies the law of i. For T use
[`counting`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterLaw.lean#L70-L77) on the nonempty
subtype of Sₖ and project to Table. Combine the two and
then the tape by [`project` and `together`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterLaw.lean#L32-L55).
Define on the whole type, also off the support,

    input k ((i,T),d)  = uₖ,
    adv k ((i,T),d)    = ((Fresh.adapter Nₖ i).machine q T).driver T Q d,
    n k ((i,T),d)      = 0.

None depends on r,h,L or w. For fixed k,T,d, dependence of
this driver on i is exactly the one in
[`public_sample`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalPublic.lean#L51-L62).
For unusable keys the same definitions work using the
constant-none branch of `decoderP`. No comparison to G is
required on those keys.

Now average (14) over i and T. We may exchange these sums
with r,h because the joint law at k is the product used
in (10). Pointwise `perTape` is exactly
[`Strong2754P.quote`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPSchedule.lean#L85-L88)
at the indicated driver. Thus Dₖ is at most

* `mainCost` with that L and w for a strong key,
* `rareCost` with w, using `L = 2^40`, for a usable key
  which is not strong.

Indeed the extra term in `rareCost` is `1−tries^0 = 0`,
including when tries is zero. No scan likelihood is being
estimated by that choice. The quote alone bounds Dₖ.
Together with (10),(13) and Oₖ nonnegative this proves (3)
with `residual k = Rₖ`. Set `gap k = [Rₖ]₊` there and zero
on unusable keys. Strong implies usable directly from
[the thresholds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyMass.lean#L18-L22).
This gives all fields of [`Comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPAveraged.lean#L65-L86),
with `other` from (5). The construction spends no extra
loss on changing the law of T or on reconstructing Y.

## 7. The remaining estimate

### 7.1 Moving a test back to the installed law

Let J be any event on e, b, r, a local table and a full
message table. It may inspect the entire physical execution
on the reconstructed oracle, including earlier paid retries.
For each usable k,

    Pr_{T,r,i,h,d}[ J(e,b,r,W,Y(i,h)) ]
        = Pr_{U∈Sₖ,r,Y}[ J(e,b,r,U,Y) ].                          (15)

Indeed, first fix r,i,h. By (11) average the indicator over
W uniform on Sₖ. This works even though the move was chosen
using r,i,h. Now use `raw_ev` at each U,r as in §5.1.
This last step requires dependence on i,h **only** via the
combined Y. It also permits an option table read if one can
first rewrite it on support to `dec` applied to Y.

Weight (15) by `keys` and the indicator of usability.
The right side is the installed probability of J and
usability, evaluating b on the actual local table by §3.1.
Thus it is at most the unrestricted installed probability
of J. In particular a bad event defined only by that
destination data can be charged under the original
**installed** law, with no division by a success or class
probability. This does not apply to a test that still uses
the source, the input tape, or unobserved values of i.
The same reasoning works for any nonnegative rational cost.

For example, (8) may only be known under an additional
hypothesis on completed owner executions. One can bound
the part of Rₖ failing that hypothesis by dropping `clear`
and using (15) on the destination failure event. On the
rest, compatibility gives the actual issue and log
conclusions of Issue log §§5–6 on supported draws.
This is a way to **locate** the debit. It supplies no bound
on it by itself.

### 7.2 Inputs to the final price

For (3) the remaining aggregate loss premise is exactly

    E_keys [1[usable] Rₖ]₊ ≤ [q · Final2754.perAction]₊,            (16)

with Rₖ taken as zero where it was not defined. It suffices
to cover the clear, moved, kept wins pointwise by a sum
of nonnegative costs and bound their aggregate mean.
Alternatively, one can retain the overlap saving in (13)
by using `[Rₖ−Oₖ]₊` as gap on usable keys.

In [the Store inputs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPTopPoint36StoreUA.lean#L34-L55)
the comparison is now supplied on paper, `hn` follows from
`n = 0`, and (1) gives the mean needed in
[Issue log §2](Uniform2754WorkerThreeIssueLog.md#2-passing-2-to-the-p-comparison)
with the all-message deletion **outside** the bias factor.
Use that change to the top argument. The same receipt,
window and honest assumptions there are still required.
In particular the proof of (1) uses the installed law,
not an assertion that the installed and original oracle
laws coincide.

This leaves the seven estimates in `Laws` and a bound such
as (16). To use the intended physical argument one must
choose the actual data in §3, prove the needed compatibility
or price its failures, and bound the residual for that very
choice. Examples of open work are consistency of the public
responses, a good offer without a release, a public read
before release, the descent through the upper verifier, and
the unexamined lower calls. Neither (7) nor (15) grants fresh
randomness for an event conditioned on a kept win. No new
positive numerical cell is claimed. This paper argument
uses the build scope in Issue log and does not report a
Lean build of the resulting comparison.
