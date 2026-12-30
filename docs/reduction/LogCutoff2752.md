# A joint bound including the instruction cutoff at 2,752

Use the 8,006 words of [SignerLog](../../src/SignLogImage2752.lean),
digest 955d7e95…a025b5, with 26 payments, 2²⁵ scans and both passes.
Under the execution and freshness premises below, for each fixed secret
sk and message m on one uniform oracle h,

    Pr[¬KeygenTie.plan.lost sk ∧
       (evalWithAnswerFn h (SignerLog.sub.run .sign (sk,m))).output = none]
      ≤ 2⁻³⁹⁰ + 2⁻⁴⁰³ + 2⁻⁴⁹³ < 2⁻³⁸⁹.

Here the loss predicate also uses h. Thus with [the key estimate](SignLogTopLoss2752.md)
the joint term fits 15667/2³⁹⁸ per message. No extra common key event
is required. This replaces the *use* of ActualCover in the probability
argument. The obstruction in [LogTail §5](Uniform2754WorkerThreeLogTail2752.md)
to a pointwise implication and to universal termination remains.
The separate universal cycle requirement is outside this result.

The [integer check](scripts/LogCutoff2752.py) runs with
`python3 -I -B docs/reduction/scripts/LogCutoff2752.py`. This is a paper
proof conditional on local program correspondence, including the batch
loop. The checker certifies inequalities, not instruction semantics.

## 1. Reference execution and retained information

Use the completed isolated searches in [LogTail §§1–3 and 6](Uniform2754WorkerThreeLogTail2752.md),
with the scan, history, call, restore, issue and startup frame invariants
there. Assume their concatenation agrees with the machine for every
prefix within the interpreter budget, including a successful HALT if
it fits. In particular on a good key the initial test passes. Assume
the physical loop effects of [Local rows §§1–2](Uniform2754WorkerThreeLocalRows.md)
at the enlarged limits, without the proposed bucket check. Include
the actual completion, old pointer lookup, filtering and cursor effects
of [the tree](../../generators/ht3_image_2752.py) and
[owner](../../generators/owner_image_2752.py), with x26 veto at lazy
Full and lazy accept, and refusal 14 causing a local failure. The
costs used below follow from those effects. We need no whole-run
fuel hypothesis.

Use packet separation, valid carries, fixed targets, menu normalization,
the independent answer blocks and retained-history correspondence of
[Failure scope](Uniform2754WorkerThreeFailureScope.md),
[Upper inputs §§5–6](Uniform2754WorkerThreeUpperInputs.md) and
[Owner redesign](FSOwnerRedesign2752.md). In particular require these
facts for every reached isolated launch through the last payment,
including failed runs and continuations that would exceed whole-run fuel.
A fresh block has the indicated uniform law conditional on exposed data.
Its local tests, queries and selected links are determined by the block
and fixed exterior data. The same upper address gives the same search,
including its second pass. Mark writes depending on a lower digit can
vary within the builder allowance. Use the scan law conditional on this
history, without conditioning on future selection, supply or issuance.
These are substantive premises for a machine instantiation.

Number the searches 0,1,2,3 in execution order HT2, HT1, HT0, owner.
The exclusions are the failed addresses at depths 1,2,3,4. Thus every
payment replays a prefix of length k in 0…3, followed by fresh searches
through failure or issue. A failed address cannot recur, a success
in the owner ends signing and every reached deeper address has already
visited its ancestors. A replay reuses its upper price, which can be
chosen at its first visit uniformly over lower mark writes.

Use the ordinary model give-up bound 2⁻⁴⁹³ of LogTail §3. Also discard
reaching 15 failures. The enlarged F(N) there gives payment probability
at least 123456/10¹⁰ and failed payment probability at most 98704/10¹⁸
per scan through the fifteenth payment, as in
[LogCap §4](Uniform2754WorkerThreeLogCap2752.md). Summing any preceding
skips gives the fifteenth power of their ratio, below 2⁻⁴⁰³. This uses
only the original log and its rates. There is no moving limit here.
It remains to price **successful reference paths of lengths 1 to 15**.
Absent physical output on these requires at least 2³⁶ instructions.
The interpreter decrements one per instruction, including HASH.

## 2. Matching counts

Let Z count label matches between two independent length n lists
uniform on b residues. For any μ>0, 0<z<1 put

    Φ = Σᵢ μⁱ exp(μ zⁱ)/i!
    Pr[Z < k] ≤ z^(1−k) Φᵇ (n/(e b μ))^(2n).

To see this, give each residue independently a pair of counts i,j
with probability μ^(i+j) z^(ij)/(i! j! Φ). Write L,R for the sums of
the two counts across residues. Expanding the multinomials gives

    E[z^Z] = Φᵇ (n!/(b μ)^n)² Pr[L=n,R=n].

Given all left counts the right sum is Poisson with some mean.
Its mass at n is bounded by exp(−n)nⁿ/n!, the maximum over all
means. The left sum unconditionally is also a mixture of Poisson
variables, by conditioning in the other direction. Multiply the
two bounds and use Markov. This removes both local factorial costs.
With low 120 bits reduced modulo b, multiply by (1+b/2¹²⁰)^(2n)
by pointwise domination. All nontrivial matching sites here use
those bits, including the low byte at owner tips.

One other use is for any fixed rectangle of r,s ≤ n independent
positions. Under uniform residues pad to n,n. The conditional mean
of the enlarged centered count given the rectangle is the original
centered count. Conditional Jensen therefore bounds its negative
exponential moment by the same full square moment. Apply the density
factor once to the original rectangle. In particular the check with
k=ceil(.974 n²/b)+1 bounds a deficit greater than .026 n²/b from
**rs/b** by 2⁻²²⁰.

In the script R=2³² is the parameter denominator and D=2⁵¹² the
arithmetic scale. Only equal parameters x=y are used. The sum for Φ
uses a geometric tail from i≥2μ, with its exponential factor decreasing.
The upper exponential uses (1−u/2⁵⁰)^(−2⁵⁰) at argument u. The lower e
uses 61 Taylor terms rounded down. Mantissas are rounded up after
each product and binary rescaling. Parameter hints, including the
bisection, need no accuracy assumption.

## 3. Pricing entry to the second pass

At a site of demand t with children capped at n use the independent
potential lists, indexed by insertion ordinal, through the first
whole-value collision. At the root ignore callback stops while
counting opportunities and truncate at the offer cap N. If both
children can supply s entries, the alternating order can use all
matches in their s by s square up to the demand. A child's potential
supply is determined below its own output words. This permits
conditioning on the two supplies before using §2, by sampling fresh
words at every potential insertion, padding unused slots. The
coupling to the actual lazy pass stops at the first repeated full
value in any one list. Distinct source pairs ask distinct queries
before that, by the Local rows argument. In a double tip the
second input includes the first answer. Include a repeat of that
first answer within the tip in the collision test. Such a repeat
also forces a repeated stored answer when the second inputs agree.
For owner include the internal menu tests of Local rows as well.

Here are the details of the finite recursion in `law`. For the minimum
child supply let n=s₀>s₁>…>sₐ=0 be the cut grid. If Bᵢ bounds the
probability that this minimum is below sᵢ, and qᵢ is the §2 shortage
bound at size sᵢ for the requested k, then the parent probability is
at most

    q₀ + Σ_{i<a} Bᵢ (qᵢ₊₁−qᵢ).

Replace q by running maxima and set qₐ=1. This follows by rounding
the minimum down on each interval and telescoping. Take Bᵢ as twice
the child bound clipped to one and to the preceding B. A cut tail
can be charged at its whole B. The bottom mod-one parts supply
their full caps by 8², or by 3², 9² and 69² at HT1. There the
mod-one alternative to the 69 by 69 join modulo 16 supplies 81
deterministically, so the latter bound covers both. At owner the
menu supplies the indicated tip counts. These assertions are in
the independent construction.

Write a for the number of lazy root opportunities. The arrays
`cuts` and `bits` certify Pr[a < ceil(uN/1000)] ≤ 2⁻ᵉ in each
column u with exponent e. Use the worst owner width. Let x be
128070 times the corresponding
[screened count](../../src/Uniform2752ScreenCensus.lean) divided by 2¹⁴⁴.
The offer tape is independent of the nondraw blocks. Entry to
batch requires a<N and all a offers to have missed issue. A
lazy twin veto precludes that entry. For owners separately charge
any internal menu collision. In a bin with lower endpoint l and
upper exponent e, entry thus costs at most 2⁻ᵉ(1−x)ˡ. The lower
endpoint is the ceiling at the **next** cut.

Here and below use the completed first lists F, whole lists E and
ordered second selections O of [Top loss](SignLogTopLoss2752.md),
with the corresponding paid-tree capacities. The source-index proof
there applies verbatim at joins. At tips use nonce order or menu order.
In particular a continued partner cursor never rescans an old pair,
the completion uses the sum of the two child lengths as its step
bound, and an old pointer found for a second output is reused.
The root goes directly to the nested product after its children
are complete. Before a full collision in completion, every additional
insertion is at a new query. Even when a later collision occurs the
first one can therefore be priced conditionally at entry. At most
4P same-list pairs of stored positions each cost at most 2⁻¹¹⁹,
with P below. Even adding the double-tip first words at 2⁻²⁵⁶
gives at most 2⁻⁸⁶ for each upper tree. Unused fresh cells can be
exposed in actual request order. No repeat estimate is conditional
on a future high-cost path.

Outside these exceptions O is unfiltered. At root the lazy pairs
already offered form a rectangle of dimensions ceil(STEP/2) and
floor(STEP/2), since the request that failed had no supplier.
The old-root tests skip exactly the pairs of this rectangle.
All new pairs are distinct in ordered values as well as pointers,
so their callback inputs extend the independent offer stream.
For an issue on offer h use x(1−x)^(h−1). For failure after h
available offers use (1−x)^h plus the probability of fourteen
initial refusals among matching draws. By LogTail §2 the latter
is at most (21809/10⁷)¹⁴ < 2⁻¹⁰⁰. If refusals terminate earlier,
price them at the full cap. These statements use the potential
stream with stops suppressed, then restrict to the actual path.

## 4. Instruction account

Write C for total nonroot capacity and P for the sum of squared
capacities over one member of each sibling pair. Use [LogTail §6](Uniform2754WorkerThreeLogTail2752.md)
and maximize the owner columns separately. Dimensions below are
instructions except where indicated.

| Row | C | P | Base, millions | Regular batch intercept, millions | Arbitrary, millions |
|---|---:|---:|---:|---:|---:|
| HT2 | 101064 | 144058636 | 56 | 4790 | 7730 |
| HT1 | 101520 | 108655362 | 97 | 3750 | 6000 |
| HT0 | 98224 | 162441248 | 56 | 5350 | 8700 |
| Owner | 63620 | 173287348 | 81 | 5680 | 9300 |

For Base use [LogCap §3](Uniform2754WorkerThreeLogCap2752.md)
only for unchanged builders, menu, ring and outside costs. In
[the builder trace](../../src/SignLogLeafBuild2752.lean) subtract
129 per block from 124854726, 211107625, 124854769 with 570411,
917683, 570411 blocks respectively. At owner use 150 million
less 129·780143 plus 13504·(8337−129·49). The latter subtraction
is from the *upper count* with all six chains paid in full.
Each row has at least four million left for 14 hit supplements
of 65536, transitions, resets, retry, path work, reveal and final
pack. Even allocating the outside million, the 6058 prologue and
80441 pack to each reached row fits.

Here is a loop count on the original linear-search code. A slot
below means one unit of C. Charge each partner nonmatch four,
each unequal twin comparison five plus two on a low tie, each
unequal old-pair comparison five plus two on a left pointer tie,
and every nested right-out pair eight. Charge a skipped old root
match another 15 (one branch, STEP, two six-word tests and jump).
There are at most a such skips. For an offered pair charge 160
outside the nested eight. The lazy root seek through join, have,
orientation and dispatch takes at most 32, including a match test.
In batch the old tests through dispatch take at most 15. The offer
wrapper uses at most 50 through the continuation, including the
eleven saved registers, ports and jumps. The judge through the
no arm has 76 words. A new supplier's resume is also paid below.

For reproducibility the remaining linear allowances can be counted
as follows. A cap pays even for its unused positions.

* Each first entry pays 128 from its producing seek through save,
  including the final equal or empty twin exit. The tip uses at
  most six through dispatch, 56 through the branch to reduce and
  48 for reduction and save. The owner external call is in Base.
  An internal entry uses at most 40 through the matched dispatch,
  16 through HASH and setup, and the same 48. Charge prior exhausted
  supplier scans separately. One completed request per delivered
  child pays 20 through descent, 24 through resume and scan, and
  6 for final exit and advance. In the lazy phase, a saved cursor
  going directly to an exhausted scan needs at most 25 more
  instructions for seek and have, once per supplying step.
* The resulting 203 per slot leaves 22 up to 225. There are at
  most 1984 frames, at most 115 initialization words per frame,
  and one suspended descent of at most 12 frames. Even 3000
  additional launch and exit words fit with those charges and
  56 extra low-tie words per frame, since C≥54916.
* For completion keep paying first entries once. The continued
  seek and batch_draw need at most 56 extra per supplier step
  (the sum of completed child lengths bounds the steps across
  both phases). The batch seek and have can take 29 instructions.
  The 56 already covers these, truncation, exhaustion and advance.
  A second use pays 96 for the branch after the nested eight,
  lookup setup and exit, possible matched construction through
  save, and use. The found exit uses at most six comparisons and
  moves, a miss branches to the same 16 and 48 spans. Filtering,
  tip copies and left advances use at most 8+5+4 per slot.
  Another 26 per slot cover frame changes, including at most 12
  excess outstanding steps, setup of each nested loop and final
  exits (under 100 per frame). Thus 420C suffices, with slack
  for 6C more in the special twin estimate below. In particular
  batch_draw reaches have without restarting the partner stream.

It follows that lazy price through h offers, with the low-tie
allowance, is at most Base + 225C + 9P + 160h. Use 11P for an
arbitrary lazy failure. For batch the partner total is 4P, twin
tests at most 4P iterations, old lookups at most 2P iterations,
and nested scans at most P iterations. For a frame with cap c
and children of cap d, at most d older pairs use the specified
left index by distinctness of source pairs. Thus the extra left
tests cost at most 2cd there. The arbitrary column bounds

    Base + 420C + 50P + 175N + Σ_frames 2cd.

The child extensions in `check_frames` bound HT1 by extending
the longer branch everywhere. Each sibling pair contributes 4cd.
For HT2 with at most five distinct high limbs per low limb, 7060
million suffices. Indeed among M records at one low with full
multiplicities mᵢ, the loop never makes an unequal comparison to
the same full value. The excess over five per unordered pair is
at most

    2 binom(M,2) − 7 Σ binom(mᵢ,2) ≤ .3 M² + 2.5 M.

Thus 5.6 per pair plus three per record suffices. This saves
5.6P from 50P with the linear slack above. Six distinct high
limbs require six distinct fresh queries agreeing on the low.
The union bound is 2048 binom(24500,6) 2⁻³²⁰ ≤ 2⁻²²⁰. For this
and all fresh-cell union bounds use chronological independent
answers at first requests, padded if necessary.

### Lazy success

Except on a collision or at least eight low repeats in a list,
there are at most 28 low-tie pairs there. For distinct requests
the latter exceptional probability is at most
2¹¹(2³⁰/2⁶⁴)⁸ < 2⁻²⁵⁰. Full collisions at lazy upper insertions
veto success. The owner menu exceptions are charged separately.

Group issue indices into intervals of 7500, last shortened.
For right endpoint h, start with demand h at root. In succession
take s=min(child cap,1+floor(sqrt(b·demand))+padding) with
paddings 55,115,120,85, and use s as the next demand. Stop after
three levels for owner, four otherwise. At an uncapped s the §2
check gives shortage at most 2⁻³⁶. At a capped s no larger child
index can be used anyway. Outside the union over fewer than
178·15 tests, a lazy success by h uses at most s entries per
child at each indicated depth. Indeed no request beyond s can
precede completion of its square, and every demand here is an
upper bound. Replace each corresponding c² by s² in P for both
partner and twin terms. This is `lazy`. Price the union at 2⁻²³
times the full lazy weight, without multiplying by an issue rate.
For the ordinary bins multiply their endpoint weights by the
geometric issue masses.

### Regular batch

In the absence of full collisions the old lookup tie supplement
is at most 240C unless a right grandchild list has 121 equal
labels. Indeed the fixed left label must match each such right
operand. The script bounds each violation by
binom(c,121)(1/b+2⁻¹²⁰)^121 ≤ 2⁻²¹⁰ on the list of first entries.
The bottom modulus-one cases have c<121. Use independent slots
up to a first collision, as in §3.

Write n for the cap of a root child, b for the root modulus,
δ=.026n² and h for total offers used. Let A be the area of the
old rectangle and B the area of complete rows of the second
nested product actually scanned. Drop a partial final row of
at most n pairs. The overlap I consists only of pairs with both
pointers old. Let d₁,d₂ count second outputs reusing first
pointers on the two sides. Then I≤d₁d₂. Each child has at most
2n−dᵢ records. Relative to the full twin charge of five per pair,
the savings are at least 5 Σ dᵢ(2n−(dᵢ+1)/2), enough for 8I
since 2d₁d₂≤n(d₁+d₂).

The old rectangle and at most two rectangles covering B outside
the overlap have deficits at most δ/b each except on an event of
probability at most 2⁻¹⁸⁵. To justify the choice of rectangles,
fix strict descendant data of the two root children and prepare
their canonical completion as in Top loss. Before consulting the
child outputs, F, O and the source indices in E are determined.
On distinct lower data these are distinct queries at each E
position. Work on the independent words there **before** any
restriction on their values. For each possible STEP and complete
row count use the old F prefixes, and in the nested prefix take
new left rows times all right columns, then old left rows times
new right columns. Here old means inside the lazy delivered prefix.
These are fixed sets of positions for the test, even though the
event that they are used depends on their values. By §2 and a union
over at most 3(2n+1)(n+1) tests the claim follows. In particular
no independence between the three counts is needed.

Consequently A≤ba+δ and B−I≤b(h−a)+2δ. Start with 42P,
comprising 4P partner, 20P twin, 10P lookup and 8P nested.
At root replace 12n² of this by 4A+8(B−I)+8n, allowing also
another 8n for end effects. Using 15a for old skips gives price

    Base + 660C + 42P − 12n² + 20δ + 16n
       + (8b+160)h − (4b−15)a.

The first line fits the regular intercept. In particular one
cannot price the root's second scan as another full square on
every batch while keeping this estimate.

Use the exceptional weights `extra` in the script for either
outcome. For upper trees multiply the §3 entry bound by 2⁻⁸⁶ for
a first collision in completion, and add 2⁻¹⁸⁰ for all rectangle,
lookup, low-repeat and double-tip first-word exceptions. This fits
2⁻¹⁶², 2⁻¹⁵⁰, 2⁻¹³⁶ respectively. The double-tip first-word
union uses fewer than 2³⁵ pairs. For owner take 2⁻⁷⁸ including
the menu and full repeat charge of [Owner redesign](FSOwnerRedesign2752.md).
For lazy failures allow a separate 2⁻⁷⁸ at the 11P ceiling for
any first-list repeat. All these bounds overcount overlaps.

In an a-bin use l in the negative term of the price. For weight
r^price, r>1, set y=(1−x)r^(8b+160). After extracting the bin
mass and the fixed weight through intercept minus (4b−15)l,
the remaining success and failure weights are bounded by

    x r^(8b+160) yˡ Σ_{i=0}^{N−l−1} yⁱ,
    max(yˡ,yᴺ) + 2⁻¹⁰⁰ r^((8b+160)N).

The first sums all possible issue positions starting at l+1.
For the second, with all nondraw data fixed the available count
is one integer in [l,N], so the endpoint maximum suffices. The
lazy failure term outside exceptions pays (1−x)ᴺ + 2⁻¹⁰⁰ at the
full lazy price. These are the two outputs Aⱼ(r), Fⱼ(r) of `row`,
including the lazy success term and all supplements.

## 5. The replay calculation

Take α from [Digest census](../../src/Uniform2752DigestCensus.lean).
Relative to α the maximum masses of individual prefixes of lengths
0,1,2,3 are bounded by

    β = (1, 1/384, 1/(384·512), 1/193000000).

Indeed use the row sum 813696 over 29·4992·2160, uniformity of c
at fixed d and [multiplicity](../../src/Alias29Map.lean) at most
828. A history after i failures excludes at most i such last-coordinate
masses.

Charge 430 instructions per scan. From the scan head through the
skip or payment cut, [salt history](../../src/SignLogSaltHistory2752.lean)
gives one HASH and at most 101 + ticks + 322 ordinary cycles.
The [gate](../../src/Alias29DigestGateDispatch.lean) takes at most
two ticks, giving at most 425 ordinary cycles. The restore is
already included. For the instruction count, the
[scan links](../../src/SignLogScanLink2752.lean) give at most
72 + ticks + 322 ≤ 396 instructions on a skip and at most 389
on a payment, including the HASH instruction. This leaves at
least 34 instructions of slack in the charge. Sum arbitrary
skips before the next payment using

    gᵢ = α r^430 / (1 − r^430(1−α+iα/384)).

The selected scan is included. All denominators are positive in
the tested range. The payment still pays βₖ per specified replay
address before summing over addresses.

For a fixed r and replay length k, set

    U₃=F₃,  V₃=A₃,
    Uⱼ=Fⱼ + Aⱼ Uⱼ₊₁,   Vⱼ=Aⱼ Vⱼ₊₁.

Thus Uₖ covers a fresh suffix ending in failure and Vₖ one ending
in issue. We need the moments of prices stored for later replay.
At each level j<3 store a sum Sⱼ of r^price over all earlier
**fresh successes** there. Initially zero. At replay length k
the sum over distinct eligible prefixes of the products of their
stored prices is at most

    ∏_{j<k} Sⱼ.

Each eligible prefix names a distinct tuple of successful records,
one at each level. Taking every tuple only enlarges the sum.
In particular a prefix shared many times does not earn its small
first-success probability again.

Fix the sequence of replay lengths, with nₖ visits of each kind,
L=Σ nₖ and the last visit issuing. For level j put
dⱼ=Σ_{k>j} nₖ and mⱼ=L−dⱼ. For d≥1 put

    Bⱼ(d) = Aⱼ(r^(1+d)) / Aⱼ(r),     Bⱼ(0)=1,
    Tⱼ(1,d)=Bⱼ(d),     Tⱼ(m,0)=1,
    Tⱼ(m,d)=Σ_{q=0}^d binom(d,q) Bⱼ(q) Tⱼ(m−1,d−q)    (m≥2).

Use the same numerical A bounds in the ratio and the fresh
products. Then the path weight is bounded by

    (∏_{i=0}^{L−1} gᵢ) (∏_{j=0}² Tⱼ(mⱼ,dⱼ))
       (∏_{nonfinal visits} βₖ Uₖ) β_final V_final.

For a proof, work backwards with nonnegative polynomials in S.
On a fresh success at j replace each power Sⱼᵈ by the expansion
of (Sⱼ+r^price)ᵈ. In the q term the conditional success integral
including its own price is bounded by Aⱼ(r^(q+1)). Factor out
Aⱼ(r), leaving Bⱼ(q). Failure or a level never reached makes
no addition and is bounded by the same polynomial operator since
its q=0 term is the identity. Hence at each payment the fresh
suffix is bounded by its U or V times one such operator on each
j≥k, j<3. This is valid separately at every selected address.
The replay factors multiply the resulting polynomial by Sⱼ for
j<k. Summing skips preserves this bound because the stored sums
are unchanged. At a given j move each multiplication by Sⱼ inside
all the addition operators. This increases coefficients by the
binomial identity, as if even later fresh successes were available
for earlier replays. Operators on distinct variables commute.
Evaluating at zero now gives exactly the displayed T. This proof
does not require that a numerical moment majorant be the moments
of a probability distribution.

The first visit has k=0, so all mⱼ are positive. Sum over the
choice of last k and permute the middle L−2 positions with the
remaining multinomial coefficient. For L=1 use just V₀. The code
absorbs β into U,V after the suffix recursion. Minimize the bound
separately for each vector n over the 45 choices
r=1+ceil(D·86643t/10¹⁵)/D for 12≤t≤56. Products, reciprocals
and the ratios B all round upward. Powers supplied as arguments
to `row` can be rounded up by monotonicity of the true weights.

### Startup and conclusion

The ordinary startup costs at most 1040 million. Use 11P+225C
with the top dimensions in LogTail §6 and the 350 million outside
allowance of LogCap §3. The top root has no judge and only one
selection. Batch startup costs at most 4500 million by that same
section. Its probability is below 2⁻⁶⁰. In fact use the first-list
union on the 411 sites of [Top scan](../../src/Uniform2752TopScan.lean).
The `full` field of [Tested](../../src/Uniform2752TopNode.lean)
and the tally give 717·1023/2¹⁵² before the residue factor
(at most two, including modulus 524288). On adequate lists with
no repeated values firstPass picks. Same-list repeats cost at
most 59749949·2⁻¹¹⁹. These are unconditional charges. Multiply
each startup weight by the indicator of the good key and its
actual mark. The good marked events are disjoint. After summing
over them, relative to ordinary startup the price factor is at
most 1+2⁻²⁵ since r^(3460 million) ≤ 2²⁵. There is no division
by the good-key probability.

Finally multiply by r^(-(2³⁶−1040 million)) and apply Markov
on each count vector before minimization. The sum is below 2⁻³⁹⁰
(the displayed negative binary logarithm is about 391.17).
Together with §1 this gives the claimed bound. In particular
the proof requires a prefix simulation for the finite interpreter,
but permits individual successful reference paths too long to
return. No assertion here prices the universal cycle test.
