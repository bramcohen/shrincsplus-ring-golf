# One terminal price per center and recent count

**Conditional paper bound for the final eight dates at 2,752 bytes.**
At `73fd177f7b`, the fourth input of
[large_note](../../src/Uniform2752LargeCut.lean) asks for at most
114,961,936 ticks. The [integer replay](scripts/Uniform2754WorkerThreeHighTerminal2752.py)
gives **108,970,753** with one ceiling per width, load and date.
The difference is **5,991,183 ticks**. One tick is 2⁻²⁰ µG.

The new step is to weight the trace charges **before** the last frame
comparison. One trace determines one profile and one center count.
A degree-three inequality then pays for every selected degree with
one integer per pair of counts. This charges missing mass once and
reduces the number of nonzero output entries from 141,129 to 40,030.
It leaves the prefix transitions through the last edge unchanged.

Use the physical history estimates of [DeepFinal §§1–4](DeepFinal.md),
the trace cover of [DeepJointCensus §2](DeepJointCensus.md) and the
prefix error bound of [Prefix fold §5](Uniform2754WorkerThreePrefixFold.md).
The argument below gives a different implication from these inputs
to the final bill. It makes no claim of Lean verification or of a
bound on kernel resources.

## 1. The quantity to bound

Fix k = 0,1,2, width u = 16 · 2ᵏ, load n = 29,…,45 and date
j = 36,…,43. Write s = 40 when j < 40 and 44 otherwise. Put

    W = 2^20 · 10^6 · weightW k n,    H = 45−j,    Q = 2048,
    D = 2^(s−1−j),    J = Q/D,    δ = [s = 44].

In particular W already includes `Load.unitCap k`. The summand is
W · prob n (deepAt j k n), unrestricted by the early count test.
For an exact region let c count the centers and π = (a,h,m) be
the [exact snapshot profile](../../src/Uniform2754ChainLateProofGrid.lean).
Here a counts all recent lanes, **including** the c centers. Use

    0 ≤ c ≤ a ≤ n,    0 ≤ h ≤ 3,    0 ≤ m ≤ 1,    h+m ≤ a.

These follow from the disjoint recent windows, `inGrid` and the
clipping in [packed](../../src/Uniform2754ChainLateProofPacked.lean).
Define M(c,π) as the target average of the sum of
[regionWeight](../../src/Uniform2754ChainLateProofCensus.lean)
over these regions. This includes the product of reserve fees.
Use zero extension for prices outside the displayed domain.

For a descending vector X of n rates let e_d(X) be its elementary
symmetric sum of degree d. Use X(π) with h copies of 8, m of 4,
a−h−m of 2 and n−a of 1. In the following price, for each fixed c
and a, the profile enters **only through these sums at d ≥ 3**.

### Nonselected lanes

Take the integer polynomial of [Guard §3](Uniform2754WorkerThreeGuard.md)

    U = (Q+δ + Y + Z)^(n−a) (Q+4δ + 4Y + 16Z)^(a−c)
        (Q−(1−δ)J + JY)^c.

Write V for the terminal table below and B for its denominator.
Use both shifted sums

    P_r(c,a) = Σ_(i,b) [Y^i Z^b] U · V(i+r,b),    r = 0,1.

All required indices satisfy i+r+b ≤ n+1 ≤ 46. Keep c throughout.
For fixed c both sums are nondecreasing in a, since replacing an
old noncenter factor by a recent one increases its coefficients.
At j = 39 the center factor is a pure shift with numerator Q.

### Terminal table

At s = 44 use V(i,b) = I(i,b), B = 1020^5, where I is this
denominator times [merged](../../src/Alias29PinAllInvoice.lean)
for i+b ≤ 4 and zero beyond. At s = 40 use the terminal P(ℓ,i,r)
of [DeepFinal §3](DeepFinal.md#3-terminal-and-path-tables).
For the direct rows use its formula for R_kt with 8 replaced by 6
in the exponent, and only for k+t ≤ 6. Here k in V(k,b) is a
lane count. With A = 2025 · 32400^6 put B = 1020^5 · A and

    V(k,b) = Σ_(t=0)^b C(b,t) · word(k,t,b−t),
    word(k,t,r) = Σ_(i,ℓ) R_kt(i,ℓ) P(ℓ,i,r)              for k+t ≤ 6,
                = A · 6^t max_(ℓ≤4) P(ℓ,k+t,r)          for k+t > 6.

The first line for word divides both numerator and denominator of
the original direct expression by 32400². The direct distribution
is nonnegative, has mass 6^t before scaling and has i ≤ k+t.
P(ℓ,i,r) is nondecreasing in i by its binomial formula. This proves
the second bound also at sizes seven and eight. There are 28 exact
direct rows and 1,128 entries per terminal triangle. No joining
lanes have been dropped.

### A single price for all degrees

Use the path counts b(H,d) and nonnegative off and carried
multipliers A_d,C_d of DeepFinal §3. They include d!, the size
factor and the sum over final generations. At j = 39, A_d = 0.
For s = 40 take d = 3,…,10 in the first sum and for s = 44 take
d = 3,…,n. Missing template counts are zero. Define

    K(c,a,X) = Σ_d e_d(X) (A_d P_0(c,a) + C_d P_1(c,a)) / (D Q^(n+d) B)
             + [s = 40] min(1,2n/2^H) Σ_(d=11)^n 2 b(H,d) d! e_d(X)/Q^d.

In particular the extra sum has its own leaf factor and no
nonselected denominator. The history estimate is

    W · prob n (deepAt j k n) ≤ W Σ_(c,π) M(c,π) K(c,a,X(π)).          (1)

Indeed at s = 40 use the ordered inventories for the first eight
pieces and [Deep §5 (5)](Uniform2754WorkerThreeDeep.md) for the
last. In that last calculation retain each region through the
application of the reserve comparison. Its degree d ordered cost
is bounded by the reserve product times d! e_d(X(π))/Q^d. The
mixture and leaf estimate allow summing after this substitution.
At s = 44 the inventory bound applies to the sum of all nine pieces.
For the inventory terms, selected lanes with positive charge are
noncenters. Reinsert their nonselected factors with constant at
least Q before division by Q, leaving all center factors in place.
This gives e_d(X(π)) U/Q^(n+d) after extracting the reserve.
The two shifts and the template multipliers give the first sum.
These are the comparisons of DeepFinal before any upper census
or tick conversion. No class receives a separate budget here.

## 2. A degree-three weight

**Lemma.** For nonnegative vectors X ≤ Y coordinatewise and
3 ≤ d ≤ n,

    e_d(X) e_3(Y) ≤ e_3(X) e_d(Y).                                 (2)

Expand the products and fix the intersection and union of the
two subsets. The common factors are X_i Y_i on the intersection.
If its cardinality is r, the remaining set has k+ℓ elements with
k = d−r and ℓ = 3−r. On the left choose k of them for X and use
Y on the rest. On the right choose ℓ for X. Couple the choices by
summing over every inclusion T ⊆ S with |T| = ℓ and |S| = k.
Replacing X by Y on S ∖ T increases or preserves the product.
Each S occurs C(k,ℓ) times. Each T occurs C(k,k−ℓ) times. Cancel
this same positive integer and sum over intersections and unions.

For a terminal state σ write c = σ.center and a = σ.count. Use
[compatible](../../src/Uniform2754LatePrefixFold.lean) with

    x = [bit 3 set or c > 0],   y = [bit 2 set],   z = [bit 1 set],
    h₀ = min(a,x+y+z),         m₀ = min([j mod 4 = 0],a−h₀),
    X₀ = X(a,h₀,m₀),          Y_a = X(a,min(a,3),[a>3]).

Every compatible π has this a and X(π) ≤ X₀ ≤ Y_a at each
sorted position. Indeed at j divisible by four the high count
is fixed and the mid count is at most m₀. Otherwise the mid count
is zero and the high count is at most h₀. This removes the need
to read bit 0 when pricing the terminal. The ordinary transitions
still use their original flags.

The multiplier and terminal function are

    λ(σ) = ⌈64 e_3(X₀) / e_3(Y_a)⌉,
    F(σ) = λ(σ) K(c,a,Y_a) / 64.                                   (3)

Use F = 0 outside c ≤ a ≤ n. All rates are positive, n ≥ 29 and
1 ≤ λ ≤ 64 on the domain. By monotonicity followed by (2),

    64 e_d(X(π)) ≤ 64 e_d(X₀) ≤ λ(σ) e_d(Y_a)    for every d ≥ 3.

Every coefficient multiplying e_d in K is nonnegative. Thus
K(c,a,X(π)) ≤ F(σ) for each compatible profile. The same λ pays
the entire extra sum at s = 40. It is independent of every
nonselected price, of d and of the path counts.

To compute 6 e_3(X), put p_i = Σ_v X_v^i. Expanding ordered triples
of distinct indices gives p_1³ − 3 p_1 p_2 + 2 p_3. Use this integer
on both sides of the division in (3). Since p_1 ≤ 2·45+3·6+2 = 110,
p_2 ≤ 8 p_1 and p_3 ≤ 64 p_1, all signed intermediates including
the multiplication by 64 fit in 32 bits.

## 3. Apply the weight before closing the frame

Let R = rowFor k n j and L_t = layers rankPrice R t. We prove

    Σ_(c,π) M(c,π) K(c,a,X(π)) ≤ value F L_(j+1) / 2^256.           (4)

The order matters. Multiplying separate upper bounds on the full
joint numerators by prices and then adding would count a state once
for each compatible profile.

**Trace average.** For each admissible pair use the restricted
offer of [DeepJointCensus §2](DeepJointCensus.md#2-restricting-the-fee-before-averaging).
Its tariff q_(c,π) is [tariff](../../src/Uniform2754LatePrefixTariff.lean)
k π with the fee set to zero unless the decoded center count equals c.
It keeps the original label and tests. The restriction depends only
on the routes. The bucket argument there gives

    M(c,π) ≤ avg_x avg_b Σ_tr q_(c,π) tr x b.

In detail, restrict to the appropriate regions before using
`bucketSum`. On each history use
[offer_covers](../../src/Uniform2754LatePrefixTraceCensus.lean).
The covering pattern has the representative's center set by
[patOf_C_eq](../../src/Uniform2754LateSurvivalCensusPattern.lean),
so the extra test preserves its pay. The labels of two covered
regions containing the same bucket distinguish them by `region_eq`.
Apply `traceBound` and average, using `trace_on_tickets` for the
restricted offers. Only this first average inequality is needed.

Multiply by K(c,a,X(π)) and commute the finite sums with both
averages. The new tariff is

    q tr x b = Σ_(c,π) K(c,a,X(π)) q_(c,π) tr x b.

It is nonnegative. At any positive value, exactly one summand is
positive. Its c is the cardinality of (decode k x b tr).C and π
is the decoded label at j by `tariff_pos`. Hence q equals this K
times the original tariff at π. Positivity also gives legality,
so q satisfies `SoundTrace`.

**Last frame.** For a coherent frame u at j+1 and a sample satisfying
u.P and history u.H, bound q on u.prefixTrace by u.factor · F(u.state).
At zero use nonnegativity. Otherwise use the unique pair above.
The sample hits this frame for q by reflexive prefix agreement.
Apply `localFacts` to that hit, as in
[valid_done](../../src/Uniform2754LatePrefixFirstFrame.lean).
By [Core.center](../../src/Uniform2754LatePrefixCore.lean) and
[decoded_C](../../src/Uniform2754LatePrefixLanes.lean), its c equals
u.state.center. By [final_compatible](../../src/Uniform2754LatePrefixCompatible.lean)
and `decoded_label`, π is compatible with this state. Rewrite the
factor with `facts.paid`. Apply
[terminal_price](../../src/Uniform2754LatePrefixTerminal.lean) to the
positive original tariff at π, the core, flags and discounts from
these same facts. Its terminal indicator is one. Multiplying by
K and applying (3) proves the required inequality. This argument
uses coherence for q throughout. [Frame.finish](../../src/Uniform2754LatePrefixFrame.lean)
gives the bound on the frame charge.

**Earlier frames.** Put F_(j+1) = F and F_t = step rankPrice R t F_(t+1).
All are nonnegative by [step_nn](../../src/Uniform2754LatePrefixStep.lean).
Induct backwards on the frames with tariff q. At each step
[frame_step](../../src/Uniform2754LatePrefixFrameStep.lean) supplies a list
of coherent children covering every positive completion. Apply
`Frame.cover`, the inductive bounds and the last clause of
`frame_step` at F_(t+1). This bounds the node charge by the
allowance at F_t, including when there are no children.

Use [initial_coherent](../../src/Uniform2754LatePrefixBound.lean)
and `Frame.first_node` at every owner and starting set. The initial
factor is one. [box_root](../../src/Uniform2754LatePrefixBox.lean)
and [root_bound](../../src/Uniform2754LatePrefixBackward.lean)
bound the average by value F_0 L_0 / 2^256. For each integer entry
(σ,v) at t, `step_bound` gives

    v F_t(σ) ≤ value F_(t+1) (edges rankPrice R t (σ,v)).

Sum by [value_edges and value_collect](../../src/Uniform2754LatePrefixFoldLaw.lean).
Iteration proves (4). In particular the proof uses the arbitrary
continuation clauses before specializing to a terminal indicator.

## 4. Pruning and the integer comparison

Use the unchanged [prefix recurrence](../../src/Uniform2754LatePrefixFold.lean).
Delete small entries at the same thresholds as
[Large](Uniform2754WorkerThreeLarge.md) and record the same weighted
drops. Denote by E the integer from
[Prefix fold §5 (4)](Uniform2754WorkerThreePrefixFold.md#5-removing-small-entries-without-losing-the-upper-bound)
at j+1. The proof there bounds the sum of missing state weights
by E **before** the compatibility filter. Indeed the full layer
dominates the reduced layer at each key and the auxiliary weight
1+4·pending is at least one.

For the surviving last edges let v be the ordinary rounded weight
after the last rank calculation. Compute

    Z(c,a) = Σ_(σ with center c and count a) v λ(σ).

Round separately for each subset and move, including pending modes.
Only then multiply by λ and add. Equivalently first collect equal
terminal states, since λ depends only on the state. Do not apply
the compatibility filter again. Z is a weighted integer, so its
normalization is 64 · 2^256.

Let K* be the price at Y_n with each P_r replaced, separately, by
max over c = 0,…,n of P_r(c,n). It dominates F on every state.
Use λ ≤ 64, Y_a ≤ Y_n in sorted order, and monotonicity of P_r in
a at fixed c. This argument needs no monotonicity in c. Thus by
(1) and (4) the summand is bounded by

    W (Σ_(c,a) Z(c,a) K(c,a,Y_a) + 64 E K*) / (64 · 2^256).         (5)

The single missing term pays the entire price including the extra
sum. A missing unit contributes at most K* because the terminal F
was attached to the whole state. The old 2E allowance was for the
sum of missing numerators after copying a state to its compatible
profiles. Reducing that allowance in the old joint estimate alone
would require a different proof.

**Integer form.** Put L = 2^H B Q^(2n), T(c,a) = L K(c,a,Y_a)
and T* = L K*. These are integers. In the first sum of T the
factor outside e_d(A_d P_0 + C_d P_1) is (2^H/D) Q^(n−d). In the
extra sum the factor outside 2 e_d b(H,d) d! is
min(2n,2^H) B Q^(2n−d). For W = w/v with v positive the closed
row check for the printed ceiling t is

    w (Σ_(c,a) Z(c,a) T(c,a) + 64 E T*) ≤ v · 64 · 2^256 · L · t.    (6)

It only needs upper values for the left side. The replay evaluates
(5) exactly and rounds it up once per row. The total of the lost
terms before row rounding is at most 728 ticks. A single ceiling
on the entire sum of (5) gives 108,970,544, which is not used in (6).

## 5. Supply the two final fields

In [LargePort](LargePort2752.md#2-missing-suppliers) let t k n j
be the integer from the final table, extended by zero off its domain.
Take the last field of `Prices` to be

    lastTicks k n j b = if b.val = 0 then t k n j else 0.

Then `last p k n j` equals t k n j cast to ℚ by the single nonzero
term of the sum over Fin 9. The slot is only a way to store a total.
Neither this choice nor (5) bounds any individual size by the
corresponding slot. The conclusion of (6) after the physical and
prefix comparisons supplies `Physical.finalDate`. For
`Arithmetic.finalSum` the live rows below 46 are exactly the 51
width and load pairs used here. Summing the following eight rows
gives the claimed bound.

| Date | Width 16 | Width 32 | Width 64 | Total ticks |
|---:|---:|---:|---:|---:|
| 36 | 24836056 | 13618911 | 130881 | 38585848 |
| 37 | 13021048 | 7086704 | 67827 | 20175579 |
| 38 | 6554806 | 3572792 | 34244 | 10161842 |
| 39 | 5085590 | 2765096 | 26605 | 7877291 |
| 40 | 10010011 | 5469288 | 52499 | 15531798 |
| 41 | 4967730 | 2696763 | 25804 | 7690297 |
| 42 | 3306884 | 1794202 | 17174 | 5118260 |
| 43 | 2476603 | 1340332 | 12903 | 3829838 |
| Sum | 70258728 | 38344088 | 367937 | 108970753 |

The `hf` term there uses only the sum over b, so the other five
inputs of [hH1_of_inputs](../../src/Uniform2752HeavyBillParts.lean)
are unchanged. This works also with the permanent count test in
[SplitAudit §4](Uniform2754WorkerThreeSplitAudit2752.md#4-use-the-same-count-test-above-load-28).
There is no transfer of slack to a different bill.

## 6. Reproduction

Run from the root with Python 3.11 or later. A full pass also
needs a C++17 compiler and Boost multiprecision headers. Set CXX
to the compiler and any required include flags.

```sh
f=docs/reduction/scripts/Uniform2754WorkerThreeHighTerminal2752.py
python3 -IB "$f"
d=$(mktemp -d)
python3 -IB "$f" --full --save "$d/direct"
python3 -IB "$f" --via-last --save "$d/last"
cmp "$d/direct" "$d/last"
python3 -IB "$f" --replay "$d/direct"
```

The short run checks the pinned fold and its point bounds, all
174,624 degree comparisons on the profile grid, the printed
ceilings and their sum. It constructs both terminal tables, tests
both shifts on 672 small products and counts the templates. It
does not recompute the prefixes.

* `--full` replaces only the terminal and output dimension of
  [the prefix driver](scripts/Uniform2754WorkerThreePrefixFold.cpp).
  The emitted value is multiplied by λ after the ordinary ceiling.
  Through t = 43 the full weight at the next layer is below
  2^(258+t) by Prefix fold §7. The factor 64 keeps the output
  within the checked 512-bit arithmetic.
* `--via-last` uses the independent closing transition in
  [DeepJointCensus §6](DeepJointCensus.md#6-independent-final-calculation).
  It verifies the original joint digest and separately computes
  Z from the outgoing counts and flags by multiplying polynomials
  in Python. Both passes share the earlier transitions, rank
  oracle, cutoffs and price computation.
* `--replay` requires the entire pair transcript at the digest
  below and recomputes all 408 prices. The optional save path
  must be new. No local cache is needed to reproduce either fold.

For the pair digest take n, then k, then j in increasing order.
Each row lists the j+1 weighted drops followed by (n+1)² entries
of Z in order (n+1)c+a, including zeros. Write each natural in
decimal followed by a space, then LF at the end of each row.
For the ceiling digest take j, then n, then k in increasing order
and write `u n j ticks` with single spaces and a final LF per line.

| SHA-256 input | Digest |
|---|---|
| Original joint rows | `99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a` |
| Pair rows | `72dbee36a9e34470dd44c56255873e3b1fa7d3db06d164df55eb5a3901801967` |
| Row ceilings | `47374c335563ef4f90cb3b1883c6badae03b60eb55b7487b0e7007f299065e4d` |

The checks cover the weighted terminal and the finite arithmetic.
A formal proof still needs the history, frame and pruning comparisons
and a certified evaluation or upper bound in (6). The smaller
endpoint table leaves the earlier prefix state count unchanged.

## Row ceilings

| Width | Load | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 29 | 12248243 | 6364108 | 3206076 | 2474126 | 4936881 | 2433381 | 1615677 | 1208020 |
| 32 | 29 | 6071797 | 3127548 | 1578881 | 1214733 | 2440570 | 1194401 | 792700 | 591280 |
| 64 | 29 | 57668 | 29580 | 14953 | 11489 | 23155 | 11295 | 7497 | 5587 |
| 16 | 30 | 6449092 | 3380804 | 1697747 | 1317589 | 2598955 | 1288428 | 856484 | 641508 |
| 32 | 30 | 3519809 | 1828406 | 919700 | 711370 | 1413767 | 695503 | 461906 | 345033 |
| 64 | 30 | 33768 | 17465 | 8796 | 6795 | 13547 | 6641 | 4411 | 3292 |
| 16 | 31 | 3255821 | 1725281 | 869580 | 677846 | 1312455 | 657546 | 439490 | 329511 |
| 32 | 31 | 1956558 | 1027050 | 518252 | 402471 | 785552 | 390391 | 260515 | 194722 |
| 64 | 31 | 18963 | 9911 | 5007 | 3883 | 7603 | 3765 | 2512 | 1876 |
| 16 | 32 | 1577182 | 839080 | 422220 | 331201 | 635615 | 318668 | 213365 | 160335 |
| 32 | 32 | 1043502 | 549521 | 276648 | 216089 | 418489 | 207925 | 138903 | 104007 |
| 64 | 32 | 10218 | 5356 | 2699 | 2107 | 4092 | 2026 | 1353 | 1013 |
| 16 | 33 | 734670 | 397961 | 200825 | 158317 | 296141 | 151137 | 101688 | 76516 |
| 32 | 33 | 535103 | 286796 | 144678 | 113502 | 214422 | 108375 | 72698 | 54475 |
| 64 | 33 | 5295 | 2825 | 1426 | 1119 | 2118 | 1067 | 715 | 536 |
| 16 | 34 | 329552 | 179842 | 90684 | 72001 | 132765 | 68046 | 45893 | 34632 |
| 32 | 34 | 264159 | 142483 | 71747 | 56645 | 105659 | 53555 | 35984 | 27021 |
| 64 | 34 | 2641 | 1418 | 715 | 566 | 1055 | 532 | 358 | 270 |
| 16 | 35 | 142731 | 78505 | 39592 | 31657 | 57469 | 29626 | 20049 | 15171 |
| 32 | 35 | 125866 | 68351 | 34384 | 27312 | 50241 | 25576 | 17231 | 12963 |
| 64 | 35 | 1272 | 687 | 346 | 277 | 507 | 257 | 173 | 132 |
| 16 | 36 | 59695 | 33249 | 16815 | 13536 | 24013 | 12541 | 8525 | 6468 |
| 32 | 36 | 57886 | 31796 | 16022 | 12794 | 23043 | 11866 | 8027 | 6047 |
| 64 | 36 | 591 | 323 | 163 | 134 | 235 | 121 | 82 | 64 |
| 16 | 37 | 24049 | 13571 | 6858 | 5569 | 9668 | 5105 | 3474 | 2647 |
| 32 | 37 | 25625 | 14237 | 7158 | 5759 | 10173 | 5286 | 3578 | 2705 |
| 64 | 37 | 265 | 147 | 74 | 65 | 105 | 55 | 37 | 32 |
| 16 | 38 | 9438 | 5383 | 2737 | 2242 | 3801 | 2026 | 1388 | 1063 |
| 32 | 38 | 11046 | 6189 | 3127 | 2535 | 4384 | 2293 | 1562 | 1186 |
| 64 | 38 | 116 | 65 | 33 | 36 | 46 | 24 | 17 | 18 |
| 16 | 39 | 3556 | 2061 | 1051 | 873 | 1431 | 774 | 533 | 413 |
| 32 | 39 | 4564 | 2593 | 1312 | 1077 | 1805 | 956 | 655 | 503 |
| 64 | 39 | 49 | 28 | 14 | 18 | 19 | 10 | 8 | 10 |
| 16 | 40 | 1312 | 773 | 394 | 336 | 528 | 290 | 200 | 159 |
| 32 | 40 | 1845 | 1062 | 537 | 453 | 729 | 390 | 268 | 212 |
| 64 | 40 | 20 | 12 | 7 | 14 | 8 | 5 | 4 | 8 |
| 16 | 41 | 470 | 280 | 144 | 131 | 189 | 105 | 73 | 63 |
| 32 | 41 | 723 | 420 | 214 | 185 | 285 | 154 | 107 | 87 |
| 64 | 41 | 8 | 5 | 3 | 14 | 4 | 2 | 2 | 9 |
| 16 | 42 | 164 | 99 | 52 | 55 | 66 | 37 | 27 | 28 |
| 32 | 42 | 276 | 161 | 83 | 80 | 109 | 59 | 42 | 39 |
| 64 | 42 | 3 | 2 | 2 | 16 | 2 | 1 | 1 | 10 |
| 16 | 43 | 56 | 35 | 19 | 42 | 23 | 13 | 10 | 25 |
| 32 | 43 | 102 | 61 | 32 | 40 | 40 | 22 | 16 | 21 |
| 64 | 43 | 2 | 1 | 2 | 20 | 1 | 1 | 1 | 13 |
| 16 | 44 | 19 | 12 | 8 | 35 | 8 | 5 | 5 | 22 |
| 32 | 44 | 37 | 22 | 12 | 27 | 15 | 8 | 7 | 16 |
| 64 | 44 | 1 | 1 | 2 | 24 | 1 | 1 | 1 | 15 |
| 16 | 45 | 6 | 4 | 4 | 34 | 3 | 2 | 3 | 22 |
| 32 | 45 | 13 | 8 | 5 | 24 | 5 | 3 | 3 | 15 |
| 64 | 45 | 1 | 1 | 2 | 28 | 1 | 1 | 2 | 18 |
