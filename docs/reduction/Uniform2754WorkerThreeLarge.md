# A direct bound on the high-load bill for all 44 dates

**Paper proof, unrefereed.** Applying the cut to the original loads gives

    10^6 · largeBill (during deepRate) ≤ 520,025,277 / 2^20 < 495.934751 µG.

This is the D inequality of the [common receipt](CandidateObligations.md).
It does not establish the other entries of that receipt. The
[calculation](scripts/Uniform2754WorkerThreeLarge.py) is external to Lean.

| Load q | First slot j | Method | Ticks of 2⁻²⁰ µG |
|---|---|---|---:|
| 46 ≤ q < edgeCut k | 0…43 | All regular draws, Sweep | 5,284,316 |
| 29…45 | 0…25 | First, including one common spill | 390,492,639 |
| 29…45 | 26…35 | First with a terminal cap and guard edges | 9,286,386 |
| 29…45 | 36…43 | Joint prefix and final covers | 114,961,936 |
| | | **Total** | **520,025,277** |

Each row uses the actual number of tickets. This bypasses the grouped
estimate in [Deep §§2–4](Uniform2754WorkerThreeDeep.md), including
its selector, ordered grid, reserve, `DeltaPriced` and `OneTerminal`
hypotheses. The only part of Deep used for a price here is its §5
formula (5) on dates 36…39. The earlier conditional calculation
remains separate.

## 1. The cut and the probability space

Use [largeBill](../../src/Alias29ContactsOccurrence.lean),
[during and deepRate](../../src/Alias29Balance.lean) and
[edgeCut](../../src/Alias29ContactsWaveCases.lean). Write T=2²⁰,
u=16·2^k, with k=0,1,2. Take q labelled helper tickets and one
target ticket independently and uniformly. Let Eⱼ be
[`deepAt j`](../../src/Alias29ContactsPartition.lean) on this draw.
The events are disjoint by [First](../../src/Alias29ContactsRepair.lean).
At a smaller first slot both Direct and Immediate fail, while a
larger first slot requires one of them at the smaller slot. Therefore

    T · 10^6 · largeBill (during deepRate)
      = Σ_(k,q) W(k,q) · Pr[⋃_(j=0)^43 Eⱼ],
    W(k,q) = T · 10^6 · npos k · Load.common k q · Load.unitCap k.

Indeed `occurrenceCost` is the ticket average with one unit cap.
Distribute the sums inside `Load.unscaled` as in
[weighted](../../src/Uniform2754HighSourceBill.lean). The two
indicators give 28 < q < edgeCut k. The inclusive upper limits
are 68, 72 and 73. [Early §§1–2](Uniform2754WorkerThreeEarly.md)
gives the exact weights and their derivation. They are positive.

For the 78 pairs with q ≥ 46 every Eⱼ requires `Event.regular`.
[Sweep §1](Uniform2754WorkerThreeEarlySweep.md) bounds its entire
probability. The corresponding part of Early already pays for
**all 44 dates**. No late terms from these loads are added.

For each of the other 51 pairs let A be the permanent count limits
of [First §8](Uniform2754WorkerThreeEarlyFirst.md), on the actual
runs and arrivals. The same A works at every first slot. Thus

    Pr[⋃ Eⱼ] ≤ Pr[¬A] + Σ_(j<26) Pr[Eⱼ ∩ A]
                       + Σ_(26≤j≤35) Pr[Eⱼ ∩ A]
                       + Σ_(36≤j≤43) Pr[Eⱼ].

The first two terms together are bounded by `early.low` by the
proof of First Lemma 11. In particular use the estimate for
Pr[¬A] in §8 before restricting it to a first date. The last
sum can include exceptional draws again. All terms have positive
sign. The following sections bound the two remaining sums.

## 2. Live cells up to the terminal date

Fix 29 ≤ q ≤ 45 and 26 ≤ j ≤ 35. Keep the notation, orientation
and marker selection of First §§2–3. The first sibling occurs at
j+1. Put s=j+10. Depth nine is available since s≤45. In the 512
cells at that depth let G be those missed by the large markers
(ages zero through five), and X the cells in G hit by the small
markers (ages six through eight, including endpoints here).
By [firstCone](../../src/Alias29ContactsDeepSplit.lean) every
cell in G outside X is open at s. It is Joined with height 46−s.

For 2≤h≤6 let Mₕ(G) count the residues of 2^h x+t modulo 2049
for x in G and 0≤t<2^h. Put r=min(h,46−s). With the known-site
caps K of [Sites §2](Uniform2754WorkerThreeEarlySites.md) we have

    Mₕ(G) ≤ 2^h |X| + 2^(h−r) (K_(s+r) + q (2^r−1)).                 (1)

Indeed a word of r turns from the open cells either ends at a known
site or uses the Sent alternative at some step i=1,…,r. At most q
distinct sites are sent at that step, with at most 2^(r−i) images
each. This gives the expression in parentheses by the same union
bound as First Lemma 1. Frame translation and reversal preserve
cardinality. Every residue has at most 2^(h−r) formal descendants
under the remaining doublings and binary additions. This last
count uses sets of residues only. In particular when r<h we stop
the physical argument at 46 with K₄₆=q. Each cell of X can add at
most 2^h images, which gives (1).

In all 17·10·5 cases `caps` checks that the second term on the right
of (1) is at most the original

    Cₕ(q) = max_(0≤i≤25) K_(i+10+h) + q (2^h−1).

Consequently First (1), including its simpler h=2 consequence,
applies verbatim. This is why the original interval sums
`EarlySieve.upper(q,r₀,0,triple)` suffice, where r₀ is the first
site price. All first-marker dates are supported. This argument
covers incomplete siblings as well as complete ones.

## 3. First markers supplying the guard

Keep B=2048, the denominator for a site, and use n=44−j in this
section. The last first marker is at j+9≤44. All ordinary heads
retain First §§4–7. In particular the first possible ordinary head
is at j+10, and the restriction on its residue at that date still
holds. A guard head at 44 has its own geometry. For n≥11 the
original first allowances already cover all destination residues.
There are two changes.

### The compulsory exit

When the near endpoint is an A and its bit does not give an arrival,
it releases at j+z+2 with displacement one. By Sites §4 only lags
nine and ten can have excess at the guard. Lag ten is paid by
the existing extra unit in `EarlyArcs.allowances`. At lag nine
add three units. This can occur for n=z+11, hence n=11,12 for
triples or n=11,…,16 otherwise. These blanket additions allow
the actual near age to be chosen later. The arrival alternative
is in the run counts. No extra release is used in that case.

### A guard head at n=9 or 10

For a fixed target, a marker of age i at x is at a position with
coordinate 1024+x in its frame. For lag d=n−1−i>0 its successors
after advancing the origin have coordinates in

    (2x−1)·2^(d−1) + [0,2^d)   modulo 2049.

At a reachable residue use excess numerator 2^(11−d)−1 as in
First §4. In the oriented frame the target at the guard has
coordinate in [2^(n−1),2^n−1], since it started one step to
the right of the sibling at j+1. Relative to the target, the
noncenter guard witnesses have offsets in {±512,±513,±1024}
by Sites §5. This set is invariant under reflection.

**At n=9 only the far endpoint can supply an edge.** The target is
in [256,511]. For i≤7 and x≥1 the unreduced successors in the
display above lie in [1,383]. Their displacements lie in
[−510,127], which misses every noncenter guard offset modulo
2049. For i=8 the marker is itself at 44. Both small endpoints
were discarded in First §3. Hence 1≤x≤255, and 1024+x minus
the target lies in [514,1023]. This misses both the guard
offsets and zero. Thus no simultaneous use needs a transition
of lag zero. The remaining possibilities have x=0 and i≤5.
Their intervals nest, so a minimal set has at most one. A triple
has i≤1, giving excess at most 15. Otherwise the discounted
maximum is

    max_(0≤i≤5) (2^(i+3)−1) min(1,13/(2^(i+2)−1)) = 403/15.

The function `at_nine` checks all 514 retained site possibilities
against all target positions and offsets. It also checks these
two bounds.

**At n=10 use every residue.** For the direct donors take
`EarlyArcs.patterns` and the same endpoint discounts as in First
§4. Across the three triple patterns and the 479 candidate
subsets for the other branch, `direct` maximizes the sum of
incident discounted excesses over all 2049 residues. The subsets
come from the private-cell test after deleting interior ages ≥3.

For a remaining donor at fixed age i=3,…,8, the sum of the excesses
over interior x at a specified destination is bounded by
(2^(i+1)−1)ρ. The intervals for successive x are disjoint, with
total span less than 2049. Hence it suffices to take

    ρ = max_(3≤i≤8) (2^(i+2)−1)/(2^(i+1)−1) = 31/15.

The function `interior` also checks the incidences directly.

One can bound the direct column without a search. At n=10 the
lifted intervals lie in [−256,768), of length below 2049. Inside
[0,512) at most two can hit a given point, by the private-cell
test on the first intervals at depth nine. At most one can have
age ≥2. The age-two intervals partition this range and every
older direct site is an endpoint nested in its end interval.
Outside the range only a single endpoint can contribute. The
undiscounted excesses at ages zero and one are 3 and 7. At ages
two through five the discounted direct excess is at most 15,
by the two endpoint factors of First §4 and the age-two value 15.
This gives 7+3 on triples and 15+7 on the other branch.

| n | Triple direct | Other direct | ρ | Added to triple | Added to other |
|---:|---:|---:|---:|---:|---:|
| 10 | 10 | 22 | 31/15 | 3 | 63 |
| 9 | 15 | 403/15 | 0 | 15 | 27 |

The one-edge restriction pays for the discount in
the direct subset. In the remaining part, the large-donor deletion
in First Lemma 2 uses only the fixed-age sum just bounded. Its small
list uses the weighted sum bounded by

    Σ_(i=6)^8 2^(9−i) (2^(i+1)−1) ρ ≤ 3·1024 ρ.

Hence the same first price at each near age pays for any fixed
list of heads with the direct allowance alone on triples and
that allowance plus 26ρ otherwise, divided by B at each head.
Here 26 is the donor divisor of First §4. The argument retains
the simultaneous bound for all visits.

The last two columns top up the two integer guard prices of
`EarlyPrices.dated`. At n=10 their original first allowances are
7 and 13. At n=9 both are zero. Round the additional amount up.
Apply the additions for the compulsory exit separately. These
are guard adjustments only. The price r₀ used for earlier first
markers, including a marker at 44, uses ordinary incoming prices
before the guard and has no dependence on these new edges.

The simultaneous-contact test above leaves the guard separation
in Sites §3 intact. In particular a tested guard label is still
unavailable for a site at 45. A position through 44 uses no bit
at 44, so the terminal column law after the position charges is
unchanged by [draw, drawSite and sameEnd](../../src/Alias29ContactsDraw.lean).

### Summing the additional schedules

The remaining schedule and the directed rounding of First Lemmas
4–11 apply. In particular the latest ordinary first contact is
at j+9, the free slot or compulsory A test is no later than j+6
and the post-first live roots run through 35 only. Consequently
the near cases read turns of the original 44-turn route and the
same block flags suffice, including the empty post-first range
at j=35. The argument for later roots still uses Sites §2 on
the actual range j<t≤35 and complete suffixes at 36…43.

For fixed u,q sum the bracket differences for j=26,…,35 and both
branches with these guard prices. Divide by u^q 2^200. As in First
Lemma 11 this bounds Σ Pr[Eⱼ ∩ A] over these dates. There is no
new spill. Multiply by W and round up once for this pair.

## 4. Eight dates at the original loads

For 29≤q≤45 and 36≤j≤43, apply the
[physical partition](../../src/Uniform2754ChainRepairPhysicalClasses.lean).
The partial term vanishes. The size labels are 3,…,10 and 11,
where 11 includes all lengths at least eleven.

Use one [joint prefix](Uniform2754WorkerThreeGuard.md) per (k,q,j)
with the actual q. In the notation of Guard §2 let Y[c,π] be
the integer output for center count c and profile π=(a,h,z),
and E₀ the loss allowance before the factor two. Use the same
cutoff for both. That section gives a paper proof for a restricted
fee with the added center-count condition. This step matters even
at a single load. A margin over π alone would not justify
conditioning the final inventory on c.

* At j=36,…,39 apply Guard (1) at stop 40 to sizes 3,…,10.
  In the definition of [ordered](../../src/Uniform2754ChainLateProofDefs.lean)
  these are exactly the eight smaller labels on these dates.
  At j=40,…,43 apply Guard (2) at stop 44 to the sum of all
  classes. Both estimates apply at fixed load before any use of
  a group coefficient. Take the nonnegative multiplier before
  the unit cap to be T·10^6·npos k·Load.common k q. Thus Guard's
  W is exactly W(k,q) of §1. Use (7) of Guard §5 with its 2E₀
  allowance. The ceiling is taken per output label, including
  the aggregate label 11. At stop 44 only the sum is asserted
  to bound the physical sum.
* At j=36,…,39 there is one more charge. Sum Y[c,π] over c,
  and add 2E₀ to the entry (q,3,1) before taking
  [moments](Uniform2754WorkerThreePrefixFold.md). This gives
  the vector x in Prefix fold (2). The extra output index c
  changes only where final weights are added. Each
  missing term has a profile whose sorted rates are bounded by
  those of (q,3,1). Its elementary symmetric coefficients are
  therefore no larger at any degree. This use of 2E₀ bounds the
  missing part of the additional charge, independently of its
  use in Guard (7) for the eight smaller labels.

  Put H=45−j. By [Deep §5 (5)](Uniform2754WorkerThreeDeep.md)
  the last label costs at most

      W(k,q) · min(1,2q/2^H) · Σ_(d=11)^q 2 b(H,d) x_d

  in ticks. Here b counts complete trails, H is 6,…,9 and the
  degree equals d. In particular no endpoint marker table is
  needed. The script rounds this expression up once.

This accounts for all 51·8=408 rows, using no comparison between
loads. For reference the integer sums are

| j | Guard (7) | Additional label 11 |
|---:|---:|---:|
| 36 | 39,501,534 | 52 |
| 37 | 20,972,542 | 51 |
| 38 | 11,118,289 | 51 |
| 39 | 8,579,348 | 51 |
| 40 | 16,184,995 | 0 |
| 41 | 8,411,261 | 0 |
| 42 | 5,758,921 | 0 |
| 43 | 4,434,841 | 0 |
| **Total** | **114,961,731** | **205** |

The right column is zero where Guard covers the full sum. The two
columns together give the last row of the price calculation in the
opening table. Adding the three calculations of §§1, 3 and 4 proves
the stated inequality.

## 5. Replay and scope

Use the sources at `ee113a28c82b35999ca111387cd6ee0c3fd856c2` for
the definitions cited by the earlier notes. The new calculation uses
the same ticket law, position modulus, ordinary words, terminal
column and unit cap. Review the positive assignment arguments of
Sites and First, the cap check (1), the guard separation in
§3, the joint refinement in Guard §2 and the population and leaf
steps for Deep (5). The hashes check arithmetic and reproducibility.
They do not supply those mathematical steps.

Run from this directory with Python 3.11 or later and assertions
enabled. The end calculation also requires a C++17 compiler with
128-bit integers and Boost.Multiprecision headers as in Prefix fold.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLarge.py --part check
python3 -IB scripts/Uniform2754WorkerThreeLarge.py --part forward
python3 -IB scripts/Uniform2754WorkerThreeLarge.py
```

The first command checks the caps and guard additions. The second
uses the forward contraction of `EarlyCheck` on all ten new dates
at (u,q)=(16,29), including the exact exit bracket test. Its ceiling
is 2,380,069 ticks, also obtained by the backward calculation.
The last command runs the whole price. The three parts can also
be run separately with `--part early`, `--part middle` and
`--part end`.

* Early reproduces the [129 rational bounds](Uniform2754WorkerThreeEarly.md).
* Middle gives 5,551,413, 3,702,880 and 32,093 ticks at widths
  16, 32 and 64 respectively.
  The SHA-256 digest of `u q ticks` in increasing (q,u) order is
  `d5ec7ff78fa35b26d7844ef996a6a8a3b10a494b9eef6d06d7aa5d8eff0bdf85`.
* End emits one joint integer transcript per row in increasing
  (q,k,j) order. The digest of the lines returned by Prefix fold is
  `99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a`.
  The digest of the price lines `k q j` followed by the nine
  integer ceilings is
  `f7eae39c6c3c10473ff8d3d6f143600ae3a8ea93353756c679bf6b27c37b9a06`.

Use single spaces between integers and a final LF on every line
for these digests. The replay uses integer arithmetic and rational
upper bounds. No historical decimal quotes enter the sum.
