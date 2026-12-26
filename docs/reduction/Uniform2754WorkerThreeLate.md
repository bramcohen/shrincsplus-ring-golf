# The direct part of the twelve late dates

**Paper proof, unrefereed.** In the units of
[the pooled decomposition](../../src/Uniform2754ChainLateProofDpPooled.lean),
one tick is 2⁻²⁰ µG. The following bound uses the original loads and widths.

    pooled direct ≤ 16,334,585 + 649,482,363 = 665,816,948 ticks.

In particular the two premises `lo` and `hi` of
[weightedDirect](../../src/Uniform2754ChainLateProofDpDirectBound.lean)
hold. This gives its quoted 723,609,753 ticks as well. The smaller number
above comes from charging our actual upper bounds in place of the larger
numerators in [the target file](../../data/Uniform2754LateDirect.csv).

| Width | Loads 3–6 | Loads 7–28 | Target for 7–28 |
|---:|---:|---:|---:|
| 16 | 12,805,308 | 540,207,352 | 587,774,493 |
| 32 | 3,411,379 | 108,360,148 | 118,499,503 |
| 64 | 117,898 | 914,863 | 1,001,172 |
| **Sum** | **16,334,585** | **649,482,363** | **707,275,168** |

This note supplies O2–O4 in [the checklist](../CHECKLIST.md).
The [replay](scripts/Uniform2754WorkerThreeLate.py) evaluates finite sums
outside Lean. All theorems below are used as mathematical statements at
`1a72f82bd73ed78793bd58ca454b82a85abbea00`. The missing imports and
the full signature theorem remain separate Lean obligations.

## 1. Reduction and units

Write n for the load, k for the width index, u=16·2^k, and j for the
zero-based date. The Lean load index is n−1. The sum in `acrossDates`
uses 32 ≤ j ≤ 43. The outer sum in `pooled` uses 3 ≤ n ≤ 28.

For 3 ≤ n ≤ 6 take the following whole-cell bounds in order of increasing
width. Each total has one natural-number argument `bits`. Use 16 in
each case. The left side is the sum of `PooledRows.charge` over dates,
so [direct_le_charge](../../src/Uniform2754ChainLateProofDpDirectBound.lean)
permits these same allowances on the direct term.

| n | Width 16 | Width 32 | Width 64 |
|---:|---:|---:|---:|
| 3 | [78](../../src/Uniform2754ChainPrefixProofTrace3U16Total.lean) | [6](../../src/Uniform2754ChainPrefixProofTrace3U32Total.lean) | [1](../../src/Uniform2754ChainPrefixProofTrace3U64Total.lean) |
| 4 | [745,299](../../src/Uniform2754ChainPrefixProofRollFour.lean) | [39,544](../../src/Uniform2754ChainPrefixProofSimple4U32Total.lean) | [320](../../src/Uniform2754ChainPrefixProofSimple4U64Total.lean) |
| 5 | [3,870,819](../../src/Uniform2754ChainPrefixProofMiddle5U16Total.lean) | [596,996](../../src/Uniform2754ChainPrefixProofLeanOnly5U32QuickTotal.lean) | [8,515](../../src/Uniform2754ChainPrefixProofLeanOnly5U64QuickTotal.lean) |
| 6 | [8,189,112](../../src/Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal.lean) | [2,774,833](../../src/Uniform2754ChainPrefixProofLeanOnly6U32QuickTotal.lean) | [109,062](../../src/Uniform2754ChainPrefixProofLeanOnly6U64QuickTotal.lean) |

These are exactly the four positive columns in `EARLY` of the
[direct fee generator](../../generators/Uniform2754ChainLateProofDpDirectFees.py).
The script checks the statement of each total against that list.
This accounts for `lo`.

For 7 ≤ n ≤ 28 apply [satDirect](../../src/Uniform2754ChainLateProofSatDirect.lean).
Its three requirements are met as follows.

1. For block b take A(b) = `sourceDeck 28 u b`. Use
   [sourceOK](../../src/Uniform2754ChainPrefixProofPacketPrice.lean) for agreement.
2. Take the invoices of §2. Their pointwise property is
   [Sat.Invoices](../../src/Uniform2754ChainLateProofSatInvoice.lean).
3. Evaluate [Sat.result](../../src/Uniform2754ChainLateProofSatRec.lean)
   as in §§3–5. Denote the result by V(u,n). In all 66 cases the exact
   integer comparison gives 0 < V(u,n) ≤ the corresponding target
   numerator N(u,n). In fact 20 V ≤ 19 N in every case.

Taking N as the amount in `satDirect` gives exactly `hi`. Taking V
instead gives the sharper entry used here. Indeed, the denominator in
[satUnit](../../src/Uniform2754ChainLateProofSatBill.lean) gives
[directFee](../../src/Uniform2754ChainLateProofDpDirectScalar.lean) without
any rescaling. With W(k,n) from [Large §1](Uniform2754WorkerThreeLarge.md),
the charge in ticks is bounded by

    ceil( W(k,n) · V(u,n) / [u^n · 4096^n · 4 · 32400^(n+1) · 2^72 · 2048^n] ).

The [weights](scripts/Uniform2754WorkerThreeEarly.py) include
`Load.unitCap` once. The same check using N gives at most the file's
tick column for each row. Those 66 allowances plus the twelve above
sum to 723,609,753. This proves the arithmetic used by `directAmounts`
and `directTotals`. Apply `pooled_le` with the smaller ceilings to get
the displayed result.

## 2. A choice of invoices

For each block b=8,9,10 take the four sheets
[S(c) = satSheet u n b c](../../src/Uniform2754ChainLateProofSatBill.lean).
Write i for the incoming bit and w=(h,x,y,z,t₀,t₁,t₂) for a window,
so h is the active count and r=x+y+z. For h+r ≤ n set

    K(i,w)   = Σ_(c=0)^3 S(c).kept i w
    B(i,h,r) = Σ_(c=0)^3 S(c).other i h r
    I.pool(i,h) = B(i,h,n−h)
    I.fine(i,age,w) = min(K(i,w), B(i,h,r))   when eligible
                      B(i,h,r)               otherwise.

Eligibility here means age=3, h≤3, x≤5, h+r≤8 and every tag in {0,2}.
The choice can be defined as zero outside the required domain. Before
block 8 use the zero page. The only reachable tags are 0 and 2, by
[Badges.raise](../../src/Uniform2754ChainPrefixProofBadges.lean) and
the definition of `shift`. The code stores them as t₀+3t₁+9t₂.

If the minimum is attained by K, age=3 gives the first disjunct of
`Invoices`. Otherwise take r itself in the second disjunct, since
r≤n−h. The pool condition holds with equality. Crucially, one compares
the sums over all four dates. A sum of four separate minima would need
a different justification. This choice uses no list of suggested
windows, ranks or prices.

## 3. Evaluating a page

Here and below ordinary polynomial coefficients are integers. Put
D=den(u,b), H=D/2048, g=num(u,b) as in
[Initial](../../src/Alias29ContactsInitial.lean), R the block alphabet
size, and M=16R. For each list of pairs (α,β) form the weights

    w(e,l) = [X^e Y^l] ∏ (1 + αX + βY)
    d = e+l,   a = h+d
    F(h,d) = D^(n−d) M^(n−a).

Thus a row with gain G(e,l) contributes Σ w(e,l) F(h,d) G(e,l).
This follows directly by expanding
[branch](../../src/Uniform2754ChainPrefixProofBranch.lean).
Indeed [amount](../../src/Uniform2754ChainPrefixProofUnify.lean)
uses exponent e+(n+1)l, injective here, with base one greater than
the coefficient sum. It supplies D^(n−d) and `bump` supplies M^(n−a).

The [pair lists](../../src/Uniform2754ChainPrefixProofNatGrid.lean)
have the following form.

* For a pooled row with parameter r use min(r,2) pairs (4H,4H),
  then r−min(r,2) pairs (H,H), then n−h−r pairs (g,g).
  For equal pairs replace X+Y by one variable and multiply its degree-d
  coefficient by binom(d,e) on expansion.
* For a detailed row of age 3 use y pairs (0,H) and z pairs (H,H).
  If t₁=2 and y>0 change the first y-pair to (4H,4H). If t₂=2 and
  z>0 change the first z-pair to (4H,H). Append n−h−r copies of (g,g).
* At age 2 use the age-3 rule with t₂ set to 2. At age 1 there is no
  y cohort. Use z pairs (H,H), changing their first to (4H,4H) and
  second to (4H,H) when present. Append the same old pairs.

For the terminal sheets take the detailed list of age 3 or the pooled
list with the indicated r. The [gain](../../src/Uniform2754ChainPrefixProofEndCharge.lean)
for date j=4b+c is

    Σ_(o,s) L(c,i,h,e,l,o,s) · J(j,o,a,s).

Here L is the [sliced library](../../src/Uniform2754ChainPrefixProofSliced.lean)
at size 28 and J the terminal price in §5. Terms with s>a vanish.
This is the [last page](../../src/Uniform2754ChainPrefixProofLastPage.lean)
with the paid labels already contracted. In particular b≥8 gives D=4096,
g=1 and R=2025 independently of width.

For a transition to the following page Q use the prefix coefficients
C(i,h,e,l,o,s,t) of §4. The gain for the pooled part is
Σ C · Q.pool(o,s), summing over o,s,t. It uses r=n−h. For the
detailed part replace the continuation by
`Sat.next n b Q age w a o t s`. This passes s>10 to the pool. Otherwise
the new active count is s and the new x is a−s. Set

    p = min(3,age+1)  if (b=0 or a≤5) and a+x+y≤9
        1             otherwise
    U(v) = 4 ceil(v/4),   T = 2 if t≠0 and 0 otherwise.

The remaining entries are exactly those of `shift` and
[move](../../src/Uniform2754ChainPrefixProofShift.lean).

| New age p | New y | New z | New tags |
|---|---:|---|---|
| 1 | 0 | min(n−a, U(x + (z if age=1 else y))) | T,0,0 |
| 2 | x | min(n−a−x, U(z)) | T,t₀,0 |
| 3 | x | min(y,n−x−a) | T,t₀,t₁ if the new z is positive, else T,t₀,0 |

For a pooled state let A be its entire pooled contribution. For a fine
state use the detailed contribution through a=10 and add the pooled
contribution with a>10. At b=0 use the detailed part alone, since the
cut is n+1 and all pairs are zero. At b=10 set A=0 in both cases.
These are the two parts of `advance` since `high` subtracts the initial
segment of the pooled sum. In either state return

    L₀ ceil((I + ceil(A / (D^n · 4 · M^(n+1))) + 12) / L₀)
    L₀ = 2^max(0,38n+89−240).

The 12 is charged even at block 10. Induction from block 10 down to
zero now identifies [the replay](scripts/Uniform2754WorkerThreeLateSat.py)
with `Sat.run`. At zero sum the fine entries with i=0, age=3, x=y=z=0
and all tags zero, weighted by binom(n,h)(u−1)^(n−h), for 0≤h≤n.
This gives V. Blocks 5–10 are identical for the three widths.

## 4. Integer rank coefficients

Here is the extraction used in [LateRates](scripts/Uniform2754WorkerThreeLateRates.py).
Read the four [alphabets](../../src/Alias29Alphabet.lean) with multiplicity.
The prefix has six families, consisting of block 0, the three widths at
block 1, blocks 2–7, and blocks 8–10. Their first usable slots are
4, 3/2/1, 0, 0 respectively. Sizes are 255, 255, 1445 and 2025.

For a fixed target let B(S) count alphabet rows strictly below it at
every position in S, with the other coordinates unrestricted. For the
four demand bits m=(i,m₁,m₂,m₃) choose the last three freely. Demands
outside the usable slots give zero. In the prefix take
F=(m₁,m₂,m₃,o). Sum over tested sets V containing F with sign
(−1)^|V∖F|. This is [signProduct](../../src/Alias29ContactsPairRankMask.lean).
A demanded test must be present. Each other axis contributes the
difference between unrestricted and tested. Consequently the grouped
threshold calculation in [pieces](../../generators/late_product/rates.py)
performs this sum once per target, allowing equal thresholds to be
combined.

To see the linear factors, take c=3 for a full block. For a terminal
slice use its actual c. Define, for a start s and indeterminate Z,

    Aₛ = Σ_(s≤v≤c, v∉V) 2^(3−v+s) B(V ∩ [s,v))
    Bₛ = 2^(s+3−c) B(V ∩ [s,4))
    center = A₀ + B₀ Z
    offer(v) = A_(v+1) + B_(v+1) Z + 16 R [v∉V] + 32 B(V ∩ {v}).

Only usable slots through c have an offer. For the restricted sender
case drop the last summand of each offer. The first two terms are the
[exit and closing spans](../../src/Alias29ContactsPairRankRoot.lean).
The other terms are the visitor and [sender](../../src/Alias29ContactsPairRankEntry.lean).
Write E and L for the sums of offers on slots 0,1 and 2,3 respectively.
With p and q twice the numbers of demands on the two pairs of slots,
the coefficient sought is that of Z^s in the signed sum of

    16 (64 R)^|m| · (e)_p (l)_q · center^h E^(e−p) L^(l−q)
                 · ∏_(v∈m) (16 R + offer(v)).

Here (e)_p denotes a falling factorial, zero for e<p, and similarly
for l. The scalar is the product of the four factors in
[manual](../../src/Uniform2754ChainPrefixProofShortManual.lean), since each
unasked slot gives 2 and a demand replaces that 2 by 128 R times its
linear factor.

For the prefix let P and T be the unrestricted and restricted versions.
For nonempty m send P to tag 2 only. For empty m send 4T to tag 0 and
2(P−T) to tag 1. This is precisely
[Kernel.quoted](../../src/Uniform2754ChainPrefixProofKernel.lean).
After summation over m, the coefficient is C by
[fetchEq](../../src/Uniform2754ChainPrefixProofFetch.lean) and
[byPacket](../../src/Uniform2754ChainPrefixProofMatRow.lean).
In the fine transition merge the tags via `raise` and keep the output
bit o and survivor count s.

For a terminal slice require m empty after c and let o indicate that m
is nonempty. Use F=(m₁,m₂,m₃,0) with slots c through 3 forced tested.
The slots beyond c are then clipped to unrestricted, so they make no
further choices or signs. Use the unrestricted sender and multiplier
1 for nonempty m, 4 otherwise. This gives
[bitsSum](../../src/Uniform2754ChainPrefixProofShortBits.lean) with the
[short offers](../../src/Uniform2754ChainPrefixProofShortSlot.lean).
At c=3 one may instead force the prefix output bit to 1. Tag 2 then
gives the nonempty branch, and tag 0 plus twice tag 1 gives
4T+4(P−T)=4P for the empty branch. This agrees with
[fourth](../../src/Uniform2754ChainPrefixProofLastCoeff.lean).
The replay checks equality of both constructions on the entire domain.

### Why the packing is exact

Use the fixed radix 2^544 of [rategen.cpp](../../generators/late_product/rategen.cpp)
for every family. The program's block argument selects the packing
path only. All alphabet and width dependence is already in the
polynomials. A row is formed at the radix with stride 29 between
successive h values. Its degree in Z is at most h+e+l≤28.

For each signed summand take the absolute scalar including its grouped
multiplicity. Multiply by the maximum of (v)_p (28−v)_q for 0≤v≤28,
by the product of the extra linear factors at 1, and by

    max(1, center(1), E(1), L(1))^(28−p−q).

This majorizes the absolute coefficient sum for any h,e,l in the row.
The sum of these bounds for each channel is checked to be below 2^543.
All extracted digits are also checked below 2^543. Starting at the
least significant digit, its residue therefore identifies the actual
signed coefficient uniquely and that coefficient is nonnegative.
Subtract it and divide by the radix to repeat. This proves there is
no hidden carry or borrow, including at a change of h.

## 5. Terminal prices

For j=32,…,43 use [degrees](../../src/Uniform2754ChainOrderedProofNativeLookup.lean).
The minimum degree is 3. The maxima are min(10,43−j) through 35,
10 through 39, and 2^(44−j)+1 thereafter. Use m for this degree to
distinguish it from the lane degree d of §3. Every terminal matrix
entry used below has m+v+w ≤ n ≤ 28.

### The integer matrix

The [level calculation](scripts/Uniform2754WorkerThreeLateTail.py)
computes the ceiling of 2^72 times the coefficient, as specified by
[levelsOk](../../src/Uniform2754ChainOrderedProofNativeExtended.lean).
Here is a way of evaluating the formula without the large memo tables.

* On dates 32–35 decode the m+1 digits of the corresponding pair in
  [Factors36](../../src/Uniform2754ChainOrderedProofNativeFactors36.lean).
  Its first entry is the base. Multiply digit q of its second entry by
  m!/(2·1024^q), and then by
  (F₈(v+1,w+q) + (D′−1)(F₈(v,w+q)+F₈(v,w+q+1)/256))/D′,
  where D′=2^(35−j). Sum before rounding. This is
  [earlySlot](../../src/Uniform2754ChainOrderedProofNativeCompiled.lean)
  with `base29`. The extra argument can require v+w+q+1=29.
* On dates 36–39 dot the pair in
  [Factors40](../../src/Uniform2754ChainOrderedProofNativeFactors40.lean)
  with (F₄(v,w), F₄(v+1,w)). Both factors are also recomputed by the
  [template sum](scripts/Uniform2754WorkerThreeGuard.py) and compared
  exactly.
* On dates 40–43 use the two [moments](../../src/Uniform2754ChainOrderedProofNativeMoments.lean)
  `first` and `second`. Each template contributes m! times its size
  factor to the first, and that amount times 2^(generation+j+1−44)
  to the second. Dot them with the two
  [terminal bills](../../src/Alias29PinAllInvoice.lean) for (v,w) and
  (v+1,w), in the same normalization as [Guard](Uniform2754WorkerThreeGuard.md).
  The bill vanishes above total argument 4. In particular date 40 uses
  this formula directly. No literal `Chart41` file is needed to evaluate it.

For clarity, F₄ and F₈ are the rational `final4` and `final8` of
[Moments](../../src/Uniform2754ChainOrderedProofNativeMoments.lean),
extended by the same finite formulas to the needed boundary. To compute
them, expand the two linear forms of each four-slot target and test mask
in [evaluate](../../src/Alias29PinAllCore.lean), using the multiplicity
of that target. The coefficient of degree a in the product of their
i-th and j-th powers, summed for masks of cardinality d, is
[`take`](../../src/Alias29PinAllScalar.lean) at (i,j,d,a). The code
multiplies by one linear form at a time. For the last bill the factor
`signed n d` is the d-th forward difference at 0 of
t ↦ n! [X^n] shapePoly(X)^t, by
[waysEq8](../../src/Alias29PinAllWays.lean) and the definition of
`diff`. Linearity permits taking that difference after summing the
bills. This gives `stageT`. Apply
[stageB and stageF](../../src/Alias29PinAllMemo.lean) successively.
Divide stageB(0,v,w) by 32400^(v+w)·2025·1020^5 for F₄, and stageF(v,w)
by 32400^(2(v+w))·2025²·1020^5 for F₈. Thus the only rounding here
is the one ceiling per matrix entry.

### Applying the matrix

For a list of [ticks](../../src/Uniform2754ChainOrderedProofNativeTariff.lean)
form the polynomial

    ∏ (idle + fresh Z + joins Y + select X).

Multiply its coefficient of X^m Y^v Z^w by level(j,m,v,w) and sum over
the permitted degrees and exponents. This is precisely
[tickRun](../../src/Uniform2754ChainOrderedProofNativeInteger.lean),
by induction on the list. The [evaluator](scripts/Uniform2754WorkerThreeLateTicks.py)
accumulates m while traversing the list. It shares equal suffixes.
Discarding a branch with too few selectable positions left is exact.
For j≥40 terms with v+w>4 are zero by the terminal bill.

In the pooled case use s center ticks, min(n−s,a−s+r) recent ticks and
the remaining cold ticks. In the detailed case let z′=min(y+z,n−x−a).
Use the following [shape](../../src/Uniform2754ChainOrderedProofNativeProviders.lean).

| Group | Count | Number carrying value 4, capped at count |
|---|---:|---:|
| 0 | a−s | o |
| 1 | x | [t₀≠0] |
| 2 | z′ | [t₁≠0]+[t₂≠0] |
| 4 | n−x−a−z′ | 0 |
| 5 | s | 0 |

All other entries carry 1. In a detailed contribution a+x≤n because
the list of pairs has length n−h−x. The detailed tariff depends on m
only through the two thresholds 3+lag and 7+lag, where lag=3−(j mod 4).
Split the degrees at those thresholds and use one list per part.
These are the [ready and readyPool](../../src/Uniform2754ChainOrderedProofNativeReady.lean)
values. For an `other` row use the pooled value throughout. For a
`kept` row use the detailed value through load 8. At larger loads use
it for a<4 when n<20 and a<3 when n≥20. Everywhere else in that row use
the pooled value with r=x+y+z. This is the
[blend](../../src/Uniform2754ChainOrderedProofNativeAfter.lean) in
`satSheet`. In particular the cutoff tests a=h+d, before reading s.

## 6. Reproduction and ledger

Use Python 3.11 or later with assertions enabled. From this directory,
the first command checks the small-load statements, all tick conversions,
22,761 level entries and the published check cases. It stops before the
prefix computation. The second runs the whole calculation. It needs a
C++17 compiler and GMP with its C++ headers.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLate.py --check
python3 -IB scripts/Uniform2754WorkerThreeLate.py --trace
```

The [terminal script](scripts/Uniform2754WorkerThreeLateInvoices.py)
constructs the invoices from the public alphabet and price definitions.
Each load line reports three ceilings in order of increasing width.
The optional `--load 7 28` restricts the computation and omits the
grand total. A full run on arm64 with Python 3.11 took 462.17 s
with peak resident size 448,544,768 bytes.

For comparison, hash decimal integer lines with one space between
fields and one LF at the end of each line, in the order specified.

| Data | Order | SHA-256 |
|---|---|---|
| Matrix | j m v w value, lexicographic in the four arguments | `0503e8991f8b05210d3249ca530051ea1b2010f444548978197d1e2e322507ea` |
| Openings | n u V, increasing n then u | `e9ae14b40391ad5d58c7a6eed0f6b7e54626c0551be2aa876c59b835ba2053b5` |

As a separate check, using the older public invoice choices at
`abba8a4bdceeb0ee65ba8ad27011940ac8b4b7fd` in the same recurrence
reproduced the 66 target numerators exactly. Of the 122,180 individual
dated entries in those files, 103,542 agree and 18,638 have a smaller
value in the present evaluation. All differences are in fourth-position
kept rows with n≥9, where the older construction applies
`JointFourthSheet.upper`. No file from that branch is used in the replay.

By [pooled_split](../../src/Uniform2754ChainLateProofDpPooled.lean)
and [weightedIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean),
the resulting inequality before projection is

    2^20 · 10^6 · Edge.late ≤ 665,816,948 + pooled projected + 384,789,314.

With the separate projection input of 89,609,654 ticks from
[weightedLateAt](../../src/Uniform2754ChainLateProofDpWeightedClose.lean)
this becomes

    10^6 · Edge.late ≤ 1,140,215,916 / 2^20 < 1,087.394635 µG.

That leaves 59,355,028 ticks under the
[batched allowance](../../src/Uniform2754ChainPhysicalInvoiceBatched.lean).
The direct computation here does not discharge the projection input.
