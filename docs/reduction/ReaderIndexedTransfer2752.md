# Indexed transfer of the three installed charges

This is the application at 4.7.3.4–6 and the counting part of
4.7.4.3. Use ReaderGridPPop2752:80–94 at 339386afd1. Retain
the original ready predicate and the population of BeforePool2752
at f9719a56e, including the same background witnessing PoolReadout.
All physical class and service obligations below remain hypotheses.

## 1. Sum indicators at fixed indices

The hD premise of ReaderLiveFees2752.eD_of asks for D0 at most
one indicator. Applying it directly to a sum of hits is unjustified.
With one exterior, one column, two indices and both hits true,
the count is two and the existential indicator is one. In
particular substituting the latter for M would also change the
middle count in the nonce proof. This is an arithmetic distinction,
independent of whether a specific packet permits a second hit.

Use the following statements with open BigOperators. In paid_indices
the type X will be the whole grid and the labels of the conditional
classes may vary with the index. The only requirements on the
summed arrays are the displayed inequalities.

~~~lean
theorem paid_indices {X : Type} [Fintype X] {N : ℕ}
    (C : Fin N → Type) [∀ i, Fintype (C i)]
    (h p : Fin N → X → ℚ)
    (a b : ∀ i, C i → ℚ)
    (cover : ∀ i, (∑ x, h i x) ≤ ∑ c, a i c)
    (local_le : ∀ i c, a i c ≤ b i c)
    (pay : ∀ i, (∑ c, b i c) ≤ ∑ x, p i x) :
    (∑ x, ∑ i, h i x) ≤ ∑ x, ∑ i, p i x

theorem common_projection {X Y : Type} [Fintype X] [Fintype Y]
    (μ : Y → ℚ) (d : ℚ) (hd : 0 ≤ d)
    (h p : X → ℚ) (f g : Y → ℚ)
    (left : (∑ x, h x) = d * ∑ y, μ y * f y)
    (right : (∑ x, p x) = d * ∑ y, μ y * g y)
    (bound : (∑ y, μ y * f y) ≤ ∑ y, μ y * g y) :
    (∑ x, h x) ≤ ∑ x, p x
~~~

For paid_indices commute both finite sums. At each i use cover,
sum_le_sum on local_le, then pay. Sum over i, including the
empty sum when N = 0. For common_projection rewrite left and
right and apply mul_le_mul_of_nonneg_left. No division by the
number of live exteriors is required. Apply paid_indices
directly on the forward source with h,p already multiplied by
their nonnegative weights. Equivalently put the common copy
factor in a,b and use the physical grid as X. Different
partitions for the three charges are allowed.

## 2. Both projections

For a grid point x = (ω,a,s) use the three unprimed Hit
predicates of ReaderGridPPop2752 at i.val and the kind at
that same snapshot from ReaderSuffixCharges2752 §2. On dead
points use zero for all six arrays. Put h equal to the
appropriate hit indicator. The three respective p are

* m · ind(deep) + rateV · ind(guard) + floorQ · ind(low)
* readerGamma · ind(middle)
* rateC · ind(upperI) + rateP0 · ind(upperS).

Here m is Uniform2754.Menu.m. Each kind indicator asks for
equality to some of that kind. Use the actual service guard,
including the decoder test, for membership. A coarse table
region used to reserve addresses need not imply a successful
decode. Neither a match to the guessed value nor the eventual
outcome of the request is part of the kind test.

To justify both projection identities for one i, first split
off the dead subtype. On the live subtype use Template.link
in SignLogInstalledGridCarrier2752:135–159 at b15134d40. After reverting the
link, the layer, suffix, labels and tree are the member fields
and the very same tape d. fullGate changes only T and Place.
The hit predicates and pre-answer kind must ignore those two
fields by ReaderSuffixCharges2752 §§1–2. Thus separately for
h and p the sums over the unused Tables D and P.spare yield
the same factor card(Tables D) · card(P.spare). Keep both key
halves in the sum. Reindex the remaining member multiplicities
by the decoder identity of ReaderJointAssembly2752 §3 before
taking any class. Apply that identity twice with the two
observations on the same decoded leaf, including usability.
Take d in common_projection equal to the copy factor times
the normalization denominator used in that identity. The
suffix tape remains in Y with its original multiplicity.
If the decoder identity is stated only for observations of
the final table, it is insufficient here. A constant final
table can hide two distinct pre-answer histories. One needs
the indicated leaf marginal, or the two separate observation
identities. None follows from a table-only marginal.

## 3. Three instances

For D and A at each index take disjoint classes of selected
locations and frozen data on the forward source. For a class c
let a be its mass of correct guesses, b its total mass times
the atom bound for the selected kind. The hit implication
suffices for cover. The reverse inequality is unnecessary.
The sum of the b is bounded by the kind bill since a selected
point is charged once at this index. A point without a selected
location makes no hit and has a nonnegative bill.

* At 4.7.3.4 use deep, guard and low, with an unavailable
  quarter zero paid as deep. The selected DeepEvent or
  quarter witness gives a correct guess at the first missing
  location by 4.4.3. Keep the potential lifts and normalized
  record kernel of ReaderSuffixCharges2752 §5. The unchanged
  visible grants and common usable indicator under variation
  are essential to local_le. A fibre cut by a successful
  comparison need not retain the original atom bound.
* At 4.7.3.6 distinguish interiors from starts before forming
  classes. Use ReaderSuffixCharges2752 §§6–8,10 for the
  endpoint-preserving variation and the ordered list of
  earlier distinct cuts. For a start the list has length
  at most 2g and the tested point is new. The coefficient
  fibre count gives rateP0. For an interior the separate
  preceding word projection gives the rateC bound. Keep
  the qualification and replay premises of 4.4.5.
* At 4.7.3.5 use the weighted contexts of partial_eM in
  ReaderMiddleProbe2752 §3. For each context take a as its
  scaled tested success mass and b as readerGamma times
  its scaled selected mass. The projected probe comparison
  across adjacent labels and exclusion counts give local_le.
  The two marginal applications there give cover and pay
  separately. Inactive contexts have a = b = 0. Equality
  of the projected probes merely in distribution cannot
  replace the specified supported lift comparison.

## 4. Exact output arrays

For each point, the sum over Fin N of the three h equals
the three corresponding counts D0, M and A separately. For M
use the witness permutation of BlockReview2752 at f9719a56e
to obtain drawMids, with the True guard and the same tree,
labels, service, MData and hid. For the p sums use the range
version of summation over Fin N, distribute constants and
apply kindCount in ReaderLiveFees2752:175–185. The three
results are liveH0, readerGamma · liveZ and liveHu. Thus after
sum3_eq and pulling out readerGamma the outputs are exactly
eD, eM, eA. The primed multiplier enters only at budget.
There is no second factor of the number of columns or of
the usable probability. This is an application proof given
the class, projection and physical premises. It makes no
independent audit or Lean claim and changes no bound.

## 5. Check of PaidTotals2752

The conditional application in PaidTotals2752 at 143b38c25
passes. Each of its three displayed binders occurs verbatim
at all three corresponding declarations in ReaderGridPPop2752
at 339386afd1. In its notation hᵢ and uᵢ already include the
kind rates. Its zᵢ is an indicator, so the middle p in §2 here
is readerGamma times zᵢ. Pull this constant through all three
grid sums and the index sum, once only.

In the link reindexing, holding a,s fixed leaves the free
sets dependent on the member and the column. The product
factor still uses the common spare width, before decoding
that spare into a quotient and a free word. Counting the
quotient alone could change a class weight. For example at
common width two the quotient cardinalities for free words
of cardinalities one and two are two and one respectively.
The respective products are both two. Template.link retains
the whole spare, which is what the review uses. The conditional
choice must be invariant under changes of both unused coordinates
after transport, including the First branch. This is exactly
the pre-answer premise of §§2–3, applied separately to charge
and hit. The observation law and the application to physical
classes still have to be supplied. This check changes no bound.
