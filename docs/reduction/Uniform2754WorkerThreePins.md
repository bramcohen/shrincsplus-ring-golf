# Projecting the site pins and the right endpoint

**Paper result, unrefereed.** One can separate the cost of
locating the marked owners from the conditional test on their
histories. Position labels may repeat. The cost uses the
number of distinct owners, while the quiet interval still
uses the marker ages. The right endpoint has a different
turn law when its owner is used again.

## 1. Exact event at a fixed assignment

Take 1≤j≤27, width W=16 · 2^k with k=0,1,2, and n
independent uniform helper [tickets](../../src/Alias29ExactDraw.lean#L10-L10).
The target is another independent uniform ticket. By
[Route](../../src/Alias29Layout.lean#L7-L10) and
[Event.path](../../src/Alias29ExternalEvent.lean#L11-L19),
each start is uniform in [0,W) and the 46 turns are
independent fair bits. Ranks are independent of these.

Fix a legal tile list g of length m and a map from tile
positions to helper labels. Write u for its image size.
For an injective map this is
[fixedRole](../../src/Uniform2754HighSourceRoles.lean#L12-L13).
For the long row use [coding](../../src/Uniform2754ChainRepairPhysicalKeys.lean#L17-L26)
and [constrained](../../src/Uniform2754ChainRepairPhysicalCodes.lean#L19-L20).
The map is then the composite of the retraction onto its
image with an injection of those u heads into the bucket.
[Extraction](../../src/Uniform2754ChainRepairPhysicalAlias.lean#L33-L62)
supplies this form even at lengths from 11 through n+2.

At a fixed target r let F_a(r) be the set of tickets for
owner a satisfying **all** its
[occupied](../../src/Uniform2754HighSourceTriple.lean#L19-L20)
tests. For an unused owner take the whole space. Put
p_a(r)=|F_a(r)|/|Ticket|. For a test E of the target and
all helpers the exact identity is

    P(all pins and E)
      = E_r [(∏_a p_a(r)) E_{b_a uniform on F_a(r)} 1_E(r,b)].

The inner draw is a product over owners. Give the summand
value zero if any fiber is empty. This follows by regrouping
the finite sum over tickets. In particular it does not
replace two pins on one owner by independent tickets.
The same formula holds for a nonnegative integrand.
Permuting helper labels preserves the law and
[sides](../../src/Uniform2754HighSourceExchange.lean#L11-L28).
The union over injections therefore costs at most the
falling factorial (n)_u times the fixed-label integral.

## 2. What must be retained on a history

Take E to be sides. By [First](../../src/Alias29ContactsRepair.lean#L135-L138)
and [suffix](../../src/Uniform2754HighSourceTriple.lean#L12-L13),
the conjunction consists of the following tests.

* At every t<j, Direct or Immediate.
* At j, neither Direct nor Immediate.
* At j<t<44, Valid, followed by the terminal Guard.

For the injective list satisfying
[fits](../../src/Uniform2754ChainRepairPhysicalSplice.lean#L47-L54),
[spliceDecomp](../../src/Uniform2754ChainRepairPhysicalPass.lean#L55-L65)
allows inclusion of restPrefix on the unused owners.
There is also a direct form for a repeated label. Let I
be the greatest age of an earliest pin among the u heads.
Whenever t<j and j+I≤t+8, the
[quiet lemma](../../src/Uniform2754ChainRepairPhysicalQuiet.lean#L32-L56)
excludes all u heads from supplying either the sibling or
an alternate child parent. Thus the same prior test must
hold on the unused owners. In the injective case I≤m−2
gives the restPrefix range j+m≤t+10. Replacing m by the
number of distinct heads in that implication would require
I≤u−2. For m≥11 the original range is empty. The pre-j
requirements of sides still apply.

Partition the product integral in §1 by histories at any
window boundary. For each test whose truth is determined,
discard a failing history and remove a passed test. For
each remaining test retain its predicate with the observed
values substituted. This gives an exact integral of the
remaining indicator on each positive slice, weighted by
the slice probability. Repeating this construction at
later cuts is the finite tower law. In particular a
partially resolved Joined test remains a predicate on
the as yet unrevealed tickets. A site at the boundary
revealed by an earlier witness remains part of the
conditioning. Independence before the history partition
does not imply independence on an arbitrary slice.

## 3. First site and repeat costs

For a tile (i,x) with i≤10 let T=j+1+i. Its site depends
only on the target through day j. Before conditioning on
other observations, the helper's lifted position at T
is uniform on [0,N), N=W · 2^T. When N≥2048 the mass of
any residue is at most ⌈N/2049⌉/N≤1/2048, since 2048
divides N. For N≤1024 the pin is impossible. Indeed the
sibling at j+1 has a lifted position S in [0,W · 2^(j+1)).
The required lifted site before reduction, from
[frame](../../src/Alias29PinCone.lean#L6-L6) and
[orient](../../src/Alias29Geometry.lean#L45-L47), is

    2^i S + 1024 + x                 if the target turn at j is 1,
    2^i S + 2^i−1−1024−x            if it is 0.

For 0≤x≤2^i the first lies between 1024 and 2048 and
the second between −1025 and −1. Neither residue is
in [0,N). Thus k+j+i≥6 is necessary.

Use oriented coordinates from now on, complementing all
subsequent turns when the target took zero on j. This
normalizes the continuing child to one and its sibling
to zero. After the translation the frame position of
a pin is 1024+x. The step law is still doubling plus
a bit modulo 2049 by orientStep.

By coding a repeated label connects an endpoint at age
i<10 to a tile (10,y). Distinct tiles at age ten have
distinct sites. They cannot use the same head. Put
L=10−i and h=2^(L−1). After L turns from the left
endpoint the lifted position modulo 2049 is −h+w,
where 0≤w<2h. From the right endpoint it is 1024−h+w.
Solving for the required site 1024+y gives

| Earlier endpoint | Feasible precisely when | Word w | First bit |
|---|---|---:|---:|
| Left, x=0 | 1024−y<h | y−1025+h | 0 |
| Right, x=2^i | y<h | y+h | 1 |

The two ranges are disjoint. A legal
[trail](../../src/Alias29CoverTrail.lean#L15-L24)
with zero gap has at most one left and one right endpoint.
Indeed [L and R](../../src/Alias29CoverBits.lean#L10-L11)
give left endpoint zero only at x=0 and right endpoint
equal to the stop only at x=2^i. Successive left and
right endpoints increase strictly by the trail rule.
Hence there is at most one eligible head for a given y.
The one word costs 2^−L conditional on the earlier site.
Taking the largest such cost over i yields precisely
[alias(y)](../../generators/deep_alias.py#L7-L9) / 1024.

Consequently the fixed-label pin density is bounded by

    2048^−u ∏_{repeated depth-ten tiles y} alias(y)/1024.

Apply this pointwise bound to the nonnegative integral
in §1. The inner law must still use the full joint pin
fibers. The product is over repeated tiles only, after
choosing the repeat pattern.

## 4. Which target bits may be averaged?

Consider the right endpoint at age i≤8 and T=j+1+i.
Work before any test of target turns after j or observation
of the endpoint owner's turn on T beyond its own site pins.
One may condition on the target through day j, all ranks,
the joint pin events and the entire prefix and forbidden
tests through j. None uses the target's next i+1 turns.
When the right owner is fresh they also leave its turn on
T free. Reuse elsewhere in the list does not change this.

Let v encode the i normalized target turns on days j+1
through T−1. At T the endpoint owner's displacement from
the target is 1024−v. Put z equal to the normalized target
turn on T and b to the endpoint owner's turn there.
Direct substitution in the step rule gives the following
exact tests at a fixed target.

| Contribution on T | Test |
|---|---|
| Visit the sibling | v=0, z=1, b=1 |
| Able to send to the sibling | v=0, z=1, b=0 |
| Enter the center | v=0, z=0, b=1 |

A send still requires its rank comparison. Averaging the
target suffix, let p=2^−(i+2). The three masses in table
order are (p,p,p) with a fresh right owner. With a reused
right owner §3 forces b=1 and they are (2p,0,2p).
All remaining mass supplies none of those three outcomes.
For an actual fixed target suffix use the tests in the
table, not the averaged probabilities.

## 5. Grouping by whether any owner repeats

The distinction at i=0 can be resolved exactly. Reuse
requires height 11. When the right endpoint is (0,1)
its left coordinate is 1024. A depth-ten tile earlier
in the trail has left coordinate max(0,2y−1)<1024, hence
y≤512. The left reuse condition in §3 is impossible for
all such y. Thus if any owner repeats, the right owner
must repeat in this case. The three masses are (1/2,0,1/2).

For 1≤i≤8 one may test a common price with masses (2p,2p,2p)
for all patterns with any reuse. These sum to at most one.
Here is the precise extra condition needed. Suppose the
conditional costs have common upper bounds V,S,E for the
three outcomes and A otherwise, with V,S,E each at least
A. The price

    A + 2p [(V−A) + (S−A) + (E−A)]

then dominates either mixture in §4 by nonnegativity of
the three differences. This argument uses a common price
even if the repeated owner is the left endpoint. With no
reuse anywhere, use (p,p,p) directly.

There is a way to dispense with the ordering condition.
For each fixed incoming slice evaluate the two prices

    (1−3p) A + p (V+S+E),       (1−4p) A + 2p (V+E).

Use the larger one for a group that may contain either
kind of right owner. If the branch bounds depend on the
kind, use each kind's own bounds in its formula. For a
vector at the next boundary take the maximum separately
at each coordinate before applying nonnegative incoming
weights. For a scalar integral with fixed weights take
the maximum after the integral, provided the kind is
fixed throughout that integral. In either version one
may retain the earlier doubled price as a third option
in the maximum. All three prices must use the same units.

A preceding Immediate or Joined test may already have
exposed relevant bits. The tables alone cannot replace a
conditional continuation on those slices by an unconditional
average. Each price still needs valid conditional branch
bounds. Using only the doubled price additionally needs
the ordering above or a direct comparison of mixtures.

## 6. Reproduction

From `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreePins.py
```

The check covers 28,672 impossible early positions, 20,500
endpoint and depth-ten pairs with 2,046 feasible, and
3,066 right-edge outcomes. It counts words on one owner
and includes both fresh and reused endpoint laws. No
numerical bound on the remaining indicator is assumed.
