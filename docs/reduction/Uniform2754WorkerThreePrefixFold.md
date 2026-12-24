# Grouped prefix moments and a bound on the rounding error

**Paper result, 24 December.** This gives a way to compute upper
moments for the projected and incomplete late terms directly from
the public prefix recurrence. The only input data are the four
alphabets in the source tree. No forecast, endpoint table, or
comparison with a different recurrence is needed. The computation
is external to Lean. The assignment of the resulting moments to a
common bill and the payment of that bill are separate issues.

## 1. Statement

Fix a width index κ in {0,1,2}, u = 16·2^κ, 29 ≤ n ≤ 77 and
26 ≤ j ≤ 43. In [HighEndpointCensusRow](../../src/Uniform2754HighEndpointCensusRow.lean)
87–88, k is this κ and e is n−1. Below, k denotes a center count.
In `Full.Alive.Prefix` let row = ⟨u,n,j⟩. Write

    N[a,h,z] = numerator rankPrice row a h z.

The [C++ evaluator](scripts/Uniform2754WorkerThreePrefixFold.cpp)
emits j+1 integers D₀,…,Dⱼ followed by 8(n+1) integers Y.
The position of (a,h,z) in Y is 8a+2h+z, starting at 0.
In the optional mode of [Guard §2](Uniform2754WorkerThreeGuard.md),
keep the final center count c. This gives 8(n+1)² entries with
index 8(a+(n+1)c)+2h+z. Summing over c recovers Y exactly.
The [Python driver](scripts/Uniform2754WorkerThreePrefixFold.py)
computes a nonnegative integer E from the D's. For any cut in [0,256],

    0 ≤ Y ≤ N pointwise,        Σ (N − Y) ≤ 2E.                       (1)

At cut 0, E = 0 and Y is exactly N. For any cut let Y⁺ be Y
with 2E added at (n,3,1). Then for 0 ≤ d ≤ n,

    Full.censusRow κ hn hj d ≤ Load.unitCap κ · moments(n,Y⁺)[d].    (2)

The arguments hn and hj are proofs of 0 < n
and j < 44. Equation (2) is a simultaneous bound on all moments.
It makes no claim that an entry of Y⁺ dominates N at the same
profile. In particular use Y⁺ with nonnegative, monotone functions
of the moments. A tariff evaluated separately at each profile
would need its own bound on the missing part.

This note uses the sources at
`ee113a28c82b35999ca111387cd6ee0c3fd856c2`. F, Q, B and M denote
the `Uniform2754LatePrefix` files
[Fold](../../src/Uniform2754LatePrefixFold.lean),
[Quote](../../src/Uniform2754LatePrefixQuote.lean),
[Bound](../../src/Uniform2754LatePrefixBound.lean) and
[Mass](../../src/Uniform2754LatePrefixMass.lean).
Take B 33–35, `Full.Alive.census_le_prefix_general`, as the
existing physical bound, with M 12–16 for its normalization.
The argument below relates the grouped recurrence in F to a
separate evaluator. `Task.initial`, `Bank.quote`, `Date.advance`,
`Date.finish` and `pack` name C++ operations. `moments` and
`inflate` are Python functions. These names do not denote Lean
declarations. The equality at cut zero, the discard estimate in
§5 and its conversion to moments in §6 are paper arguments.
The finite tests in §7 exercise implementations of those arguments.
For a fixed κ,n,j,cut,d, supplying Y⁺ and defining the polynomial
sum in §6 gives one rational inequality to check. A uniform
machine proof would also need a verified evaluator.

## 2. State and initialization

Put Q₀ = 2^48 and b = 4⌊j/4⌋. The start R is b−12 if j mod 4 < 2,
and b−8 otherwise. The row is grouped since n ≥ 29 (F 26–34).
Each date t from 0 to j consumes one layer. Before the step the
state consists of center k, count r, pending p in {0,1}, four flag
bits, group g between 0 and 7, and sorted active and retired masks.
The following invariants hold on every incoming layer.

* Busy = k+2p ≤ r ≤ n and the number of active masks is at most k.
* A mask is a nonempty subset of the previous t mod 4 positions in
  the current block. There are at most 3·(t mod 4) masks in total.

At t = 0 the only states have r = k and everything else zero
or empty. Their weights are

    ⌈2^256 · binom(n,k) · (u−1)^(n−k) / u^n⌉.                     (3)

Pascal's rule and F 13–14 agree by the integer binomial recurrence.
`Task.initial` counts down from k = n and multiplies the power by
u−1 at each step. The denominator is a power of two, so (3) is
one left shift or a single rounded right shift. This gives
`initial` (F 185–188), the base case of `layers` (F 190–192)
and the stated invariants.

For each incoming state separately, at t = R replace g by
min(7,⌈(r−Busy)/2⌉) and then r by Busy (F 77–83).
Two states resetting to the same value still contribute separately.
This matters because rounding occurs before collection.
There are s₀ = r−Busy and s₁ = n−r slots. The age is t before R
and t−R from R on. In F 97–99 the subtraction is on natural
numbers. Both programs use the same flag

    2^⌊max(0,t+12−b)/4⌋.

A rebate applies if t+8 ≥ j and the flag was absent on entry.
If t+12 < b, the flag is 1, but t < b−12 ≤ R so `emit` cannot
store it (F 114–115). Also t+8 < b ≤ j rules out a rebate.
The flags start empty. Thus the bit 0 tested by `compatible`
can only come from b−12 ≤ t < b−8 with R = b−12. In particular
that bit is possible when j = b and has to be retained. The
driver checks these conditions on every date of all fourteen rows.

## 3. Price of a closing block

The four banks correspond to blocks 0, 1, 2 through 7 and ≥8
(Q 9–14), of sizes 255, 255, 1445 and 2025. By
[Alias29Alphabet](../../src/Alias29Alphabet.lean) 6–7, the i-th
choice is the i-th little-endian 16-bit word and its four digits
are the low through high nibbles. Treat each occurrence separately.
For a target z and a four-bit mask m let B(z,m) count words strictly
below z in every selected digit.

To build `bank` the driver increments cell y+1 in a four-dimensional
array for each digit vector y. The four cumulative sums along
strides 1,17,17²,17³ give at x the number with every yᵢ < xᵢ,
by induction on the processed axes. Taking xᵢ = zᵢ at selected
digits and 16 elsewhere gives Q 16–20, including the empty mask.
Equal 16-tuples of B counts can be merged with their multiplicity
since these are the only target-dependent factors.

A block closes at t mod 4 = 3 or t = j. Set f = 2^(t mod 4) on
the last date, zero otherwise. For the multiset of masks m₁,…,mₗ,
let U be their union with f removed. With bank size L, `Bank.quote`
computes the ceiling of Q₀ times

    Σ_{S ⊆ U} (−1)^|S| Σ_z ∏ᵢ B(z, mᵢ ∩ (S ∪ f)) / L^(ℓ+1).

Here S is one of the sixteen four-bit subsets. This is precisely
Q 23–38. By inclusion-exclusion the numerator counts tuples of a
target and ℓ words satisfying the strict constraints on f, for which
each position in U has some eligible word failing strict comparison.
Thus the fraction lies in [0,1]. An empty list costs Q₀. Permuting masks does not affect the price.
A sorted multiset and the four low bits for f therefore suffice
as a cache key within one bank. Equal masks still supply distinct
factors in the product.

## 4. One step

Write P(t,d,v) for F 18–24 in integer units Q₀. `point` uses

    hits = 0 if u·2^t ≤ d, else ⌈u·2^t/2049⌉ − ⌊2^t/2049⌋.

It takes the larger of ⌈hits·Q₀/((u−1)2^t)⌉ and the released
term. The latter is zero for v true or t < 9 and otherwise
Q₀ divided by 2048,1024,512 at distances 2049,1024,1023.
For a slot total of size x in class a, `Date.advance` takes
ordinary count x for a = 0, zero for a = 1 before R and
min(x, stale) for a = 1 from R on, where stale = n for g = 7
and 2g otherwise. It prices the remaining slots with v true.
This is F 87–92, also at date t+1 where the test t < R is
still on the original date.

Split the active masks by a subset of their **positions**, with
the rest moved to the retired list. Let l be the number initially
active. For each such subset and each a' in [0,k−l], retain
i = subset size + a' centers and multiply by binom(k−l,a').
At t = j retain only i = k. This uniquely forces the full subset
and a' = k−l. This is F 41–46 and 164–174, including multiplicities
when several positions have the same mask.

When p = 0 use mode 0 and factor 4. When p = 1 the three factors
for modes 0,1,2 are 3,1,1 on a rebate and 12,3,3 otherwise.
Serving means p = 1 and mode 0. Put s = i + [mode = 2],
q = k+2 and let w be incoming weight times the binomial and
the factor. Below a pair (v,d) specifies a numerator and shift.

* **Idle** at t = j, on service, or if k > 0. Center s, count r,
  pending false, extra p and fresh false, (w,q). Use test old
  if t = j or if there is no service and i = k, else skip.
  This is the only type permitted on the last date.
* **Direct** at an earlier date for class a with sₐ > 0 and
  (a = 1 or age ≥ 9). Denote its totals at t for distances
  2049 and 1024 by N and H. All three moves have count r+a,
  pending false and fresh true. Skip has center s, extra p
  and (w(N+H),q+49). Leave has center s, extra true and
  (wH,q+48+[rebate and p = 0]). Join has center s+1, extra p
  and (wN,q+49).
* **Pair** at an earlier date only when i = k. For the ordered
  slot classes a,c require sₐ > 0 and s_c > [a = c]. Each
  class must be 1 or the age at least 8. At t+1 let I be the
  class-a total at distance 1024 and O the class-c total at
  distance 1023 on s_c − [a = c] slots. The move has center s,
  count r+a+c, pending true, extra p, fresh true, test skip
  and (wIO,q+96).

These are exactly F 126–162. The direct and pair totals are
independent of thinning, hence the evaluator can prepare up to
six direct and four pair entries before the subset loop.
It tests i = k inside the loop for pair moves.

The next flag set is the old one with the current flag added
if t ≥ R and (extra or (t ≥ b and (k > 0 or fresh))).
Test skip changes nothing. Join inserts one copy of the current bit in the
active list, leave in the retired list. Old does nothing for k > 3.
Otherwise it ORs the current bit into each remaining active mask
and fills up to k active masks with copies of that bit. Old only
occurs with all centers retained. This proves correspondence with
F 55–64,111–123. At a close, skip has the original multiset,
join and leave both insert one bit, and old uses the original
active set. Thus all three closing prices can be computed before
the subset loop. On other dates sorting the two lists separately
gives the next state.

For the invariants, s ≤ k+p ≤ Busy. A direct move needs one slot
and adds at most one to s. A pair needs two distinct slots and
adds two to the next busy count. In each case the number of
selected old slots is at most r−Busy and the number of new ones
is at most n−r. This proves the busy and count bounds. Surviving
active masks number at most i. Join adds one to that number and
the center, and old inserts only up to k ≤ s. Each date inserts
at most three masks, and a close clears both lists. At most nine
masks are stored on entry and twelve used for a closing price.

An open move with (v,d) contributes ⌈v/2^d⌉. At close it contributes
⌈v·price/2^(d+48)⌉. Round **once per subset and move**, even if
the resulting keys coincide. Omitted zero terms cannot affect a
later transition. On nonfinal dates add the rounded amounts at
equal keys. This is F 176–183 since sorting puts each equality
class consecutively. By induction on t this proves equality of
the full layers for the evaluator without omissions.

At t = j, let x indicate bit 3 of the outgoing flags or nonzero
outgoing center, y indicate bit 2 and z indicate bit 1. For outgoing
count a, `compatible` (F 194–202) takes high h in

    [min(a,x+y+[j=b]z), min(a,x+y+z)]

and mid from 0 to min([j=b and bit 0 set], a−h). `Date.finish`
adds the rounded term at every such position, as in `numerator`
(F 204–206). The sum is linear, so final collection can be omitted.
There are at most two positions per state. For j = b the high value
is fixed, otherwise mid is zero.

## 5. Removing small entries without losing the upper bound

Weight each state by W = 1+4p. Use the resulting weighted ℓ¹ sum
on layers. On date t, discard entries of the reduced layer below
2^cut **before reset**. Dₜ is the sum of discarded numerators
times W. The full layer dominates this reduced layer pointwise
by induction, since every edge is a nondecreasing function
of the incoming numerator and collection is by addition.

Write R(t,d) = P(t,d,false)/Q₀. Every slot has rate at most R at
its date and distance, even in a mixed class. For t < j put

    gₜ = 1 + n·(R(t,2049) + 3R(t,1024)/2)
           + 5n(n−1)·R(t+1,1024)·R(t+1,1023),                       (G)

and put gⱼ = 1. Before rounding, the total weighted output from
one unit of incoming mass is at most W·gₜ.

To see this, fix the subset, anonymous count and mode. Drop
the closing fraction, which is at most one. After the common
multiplier, idle costs at most one. In the direct terms near
is paid twice at half rate and far at most once at full and
once at half rate. The slot counts sum to at most n.
The sum of sₐ(s_c−[a=c]) over the ordered pairs of nonempty
classes is at most n(n−1). Only these terms give pending
children, explaining the factor 5. The common thinning factors
sum to 2^l · 2^(k−l) / 2^k = 1 before restrictions. The mode
factors sum to 4/4 for p = 0 and at most 18/4 for p = 1.
Both are at most W. On the last date there is only idle and
the thinning sum is at most one. This proves (G).

For one layer define the integer

    C(n) = (n+1)² · 2 · 16 · 8 · binom(23,9)
                   · 2^9 · (n+1) · 3 · 11 · 5.

The factor through binom(23,9) bounds the number of incoming
states. There are at most seven nonzero masks using up to three
previous positions. With active or retired status that gives
fourteen types. Multisets of at most nine of these have cardinality
binom(14+9,9), including the empty one. The remaining factors bound
subsets, anonymous counts, modes, moves and the weight W of the
child. C(n) bounds the cost of one unit of ceiling error per edge.

Let Zₜ bound the weighted difference **before** the t-th discard.
Start at Z₀ = 0. If Zₜ + Dₜ = 0 set Zₜ₊₁ = 0. Otherwise set

    Zₜ₊₁ = ⌈gₜ (Zₜ + Dₜ)⌉ + C(n).                                    (4)

Indeed the weighted difference after discarding is bounded by
Zₜ + Dₜ. On one edge with coefficient α ≥ 0 and full and reduced
inputs v ≥ v′ ≥ 0,

    ⌈αv⌉ − ⌈αv′⌉ ≤ α(v−v′) + 1.

Apply (G) to the differences and charge the extra ones to C(n).
Both layers use the same edges at a given incoming key, with
absent entries interpreted as zero. Collection preserves the
sum. Thus (4) holds, including for the last abstract layer
before applying `compatible`. Put E = Zⱼ₊₁. The at-most-two
compatible outputs give (1).

## 6. Passing to moments

Let π=(a,h,z) denote (recent, high, mid), written (a,b,c)
in [Partial §1](Uniform2754WorkerThreePartial.md). Write c_π for
`Full.census κ hn hj π`. By `censusNN` in
[Census](../../src/Uniform2754ChainLateProofCensus.lean) 20–25,
`census_le_prefix_general` in B 33–35 (j≥12), and M 14–16,

    0 ≤ c_π ≤ prefixMass κ n j π = Load.unitCap κ · N[π] / 2^256.

The equality defines the upper price. The physical census is
the quantity on the left. F 194–206 requires h≤a and z≤a−h on
every contribution to N. Thus h+z>a forces N[π]=c_π=0 even though
the grid admits the index. The vector Vπ of a compatible profile
has coordinates

    d! [X^d] (1+8X)^h (1+4X)^z (1+2X)^(a−h−z) (1+X)^(n−a) / 2048^d.

This follows by multiplying one factor at a time in
`Uniform2754ChainLateProofProfile` 16–22. By
`Uniform2754HighSourceTop.scaleLate` at j+1 and
`Uniform2754ChainLateProofProfileBound` 20–21 the quote equals
Vπ(d). The factor two in `Uniform2754ChainLateProofProfileMass.total`
16–17 cancels the division by two in `Uniform2754HighEndpointCensusRow`
27–29. Therefore

    Full.censusRow κ hn hj d = Σ_π c_π Vπ(d)
        ≤ Load.unitCap κ · Σ_π N[π] Vπ(d) / 2^256.

All factors have nonnegative coefficients. For every compatible
profile its n rates in decreasing order are bounded positionwise
by those for (n,3,1), namely three 8's, one 4 and the remaining
2's. Indeed h ≤ 3 and z ≤ 1. If h < 3, the possible 4 may
occupy one of the first three positions. All positions beyond
the fourth are 2 or 1. Each degree-d coefficient is a sum of
products over d-element subsets. Every product is nonnegative
and increasing a factor cannot decrease it. This proves the
coordinatewise bound even when d = 0. By (1) the missing sum is
at most 2E·V_(n,3,1)(d).
Adding it at the last profile is exactly `inflate`. The polynomial
loop in `moments` omits the common d!/2048^d until the end and
divides by 2^256 once. This proves (2). The group weight must
include `Load.unitCap` exactly once.

## 7. Machine ranges and checks

In `pack` the low 24 bits hold flags, count, pending, group
and center using widths 4,8,1,3,8. The rest holds the active
length and at most nine nonzero nibbles, with active first
and each list sorted. Unpacking is injective since the length
of the combined string follows from its top nonzero digit.
For the price key there are at most twelve mask nibbles and
one failure nibble, so both encodings fit in 64 bits.
The signed inclusion-exclusion has at most sixteen terms each
at most 2025^13. Even with Q₀ and the final rounding addition
this fits in the checked signed 256-bit type.

All point calculations have dates at most 44, u·2^t ≤ 2^50 and
an unsigned 128-bit product with Q₀. The driver checks 738 point inputs
through date 40. The joint calculation extends this to all 810
inputs through date 44 including both Boolean values, with rates ≤ 1/512.
Thus each total is below 2^46, the two-slot product below 2^92,
and gₜ ≤ 97491/65536 < 3/2. Pascal entries are ≤ 2^77.
The initial numerator before the power-of-two adjustment is
at most u^n ≤ 2^462. The initial weighted sum is at most
2^256 + n + 1 by the binomial theorem. If the weighted sum on
entry at t is below 2^(257+t), then (G) and the ceiling bound give

    next sum < (3/2) · 2^(257+t) + 2^63 < 2^(258+t).

Here C(n) ≤ C(77) < 2^63. This proves the bound through t = 44
for the full layer and hence also for the reduced one.

For an incoming t ≤ 43, multiply an entry below 2^300 by
a binomial below 2^78, a mode factor below 2^4, at most
2^47 for a single activation and at most 2^48 for the price.
A pair instead has multiplier below 2^92 and binomial one
since i = k. In either case the product, the rounding addition
(shift at most 223), and the accumulated sums fit in the
checked unsigned 512-bit type.

The C++ row loop checks every incoming entry and Dₜ against the
strict limit 2^(257+t). The standalone transition probe applies
the same limit to its input. Python checks each Dₜ and requires
each output profile below 2^(258+j), the bound after the last
step. Each profile receives a given successor at most once.
At j = 43 this output limit is 2^301. The 2^300 bound above
concerns entries before that step. The driver uses unbounded
integers and rational ceilings in (4). These statements assume
ordinary correct compilation, the checked input header and
normal completion. There is no machine proof of the evaluator.

Run in this directory with Python 3.11+, a C++17 compiler with
128-bit integers and Boost.Multiprecision headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --sample
python3 -IB scripts/Uniform2754WorkerThreePrefixFold.py --row 16 29 26 110
```

The first command checks source hashes, the four histograms,
point bounds and the C++ step against a second implementation
written as a direct Python enumeration. For 26 ≤ j ≤ 39 it compares 126 initial
layers, 1,476 intermediate cases and 126 last steps, with 49,291
positive outputs in total. The cases include stress states
satisfying the packing invariants. They need not all be reachable.
The second command also compares every moment of (16,29,26)
at cut 0 with the inflated rows at cuts 110,220,256 and exercises
two other widths. Its stdout SHA-256 for Python 3.11 and 3.14 is
`b4f5121b7c6d82539a760fe4135c1eb8dc8de4a402e0f061b153d11fbec06283`.
The third emits one integer transcript, before inflation.

**Referee checks.** Check the reset before thinning, the distinction
between a date and its successor in the fresh totals, the position
multiplicity of equal masks and the ceiling before collection.
In (4) check the weight on discarded pending states and the
two-output bound after the final step. In (2) check the degree
scale and the factor two cancellations separately.
