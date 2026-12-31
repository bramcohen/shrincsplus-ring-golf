# A local test for the enlarged free mask

For section 5.1.2.6 after [ReaderPoolLaw2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7f1c3d00fa2a8ba76a87d6960181a1fb52d8c52a/docs/reduction/ReaderPoolLaw2752.md).
This gives a sufficient condition for the local cylinder premise and
identifies where the stronger, single-environment comparison is needed.
The application to the full physical menu is conditional.

## The involution

Here I is the finite address space, V the word type, Y = I → V.
Write O A h z for overlay A h z, taking z on A. Fix the two key halves.
Let h be the unfiltered **physical** column before the last replacement
of free cells. Its joint law with the private coin c is the desired
original law. Encode just the eligibility and final mask by
b : Option (Set I), using none off eligibility. In particular a live
row with no free cells is some ∅. Use the finite mass

    w c A h = Pr[coin = c, b = some A, physical column = h].

Auxiliary choices including tags have been summed out. Retaining each
tag individually would require a stronger statement. On eligible rows
require the installed fixed table to agree with h outside A. A
sufficient replacement condition is

    w c A h ≤ w c A (O A h z)                    (1)

for all c, A, h, z. It is enough to check it when the left mass is
positive. It is enough also to check a single changed free word at
a time. Enumerate A without duplication and replace its words in
order. The inequality keeps the intermediate mass positive at each
step. Reverse the argument for the opposite inequality. This test
does not require an enumeration in the physical algorithm.

Here is the usable part of the target, with the local name overlay
from [SignLogInstalledGridCapacity2752](../../src/SignLogInstalledGridCapacity2752.lean).

~~~lean
theorem resample_one_mask {I V : Type} [Fintype I] [Fintype V]
    (A : I → Prop) (w : (I → V) → ℚ)
    (stable : ∀ h z, w h ≤ w (overlay A h z))
    (f : (I → V) → ℚ) :
    (∑ h, ∑ z, w h * f (overlay A h z)) =
      (Fintype.card (I → V) : ℚ) * ∑ h, w h * f h
~~~

The permutation on Y × Y maps (h,z) to (O A h z,O A z h).
It is its own inverse by evaluating at each coordinate and splitting
on membership in A. With h' and z' its two outputs, stable h z and
stable h' z' imply w h = w h'. Hence the left summand is the pullback
of (h,z) ↦ w h f h. Change variables by the permutation and sum the
constant inner summand over z. No assumption on f or division by a
fibre size is needed.

Apply this with f the indicator of any fixed output table y. Sum over
A at coin c. The right side divided by card Y is exactly the old
eligible mass at (c,y), bounded by its unfiltered mass. For a full
ColumnLaw sample, use h unchanged on ineligible rows and add their
mass back. In the finite decoder of ReaderPoolLaw, the physical h
must be available as a function of its decoded atom, including the
ineligible branch. Then live_eq follows pointwise from agreement
outside A. Multiplying the unfiltered equality by card E times card Y
gives law. If only Room is wanted, use the inequality instead.
For uniform rows multiply by the same factors and apply weight_eq
to each inner count. This is Template.prescribed, hence room_of_prescribed.
Here Y is nonempty since V is the type of 256-bit words.

## Checking (1) using a coarse cylinder

Fix a reduced record a of the forward experiment. Suppose the
ordinary physical words on an initial free set B are uniform on
Y restricted to B, with the complement fixed. The remaining
selection must be deterministic on this fibre, or any further
randomness must be split off independently first. Use A(h) for
the final free set, with A(h) ⊆ B. The local test is

    h live, h' agreeing with h outside A(h)
      implies h' live and A(h') = A(h).                       (2)

When h' is in this test it is automatically in the coarse cylinder.
Both assignments have the same mass there. Thus the contribution
of a to the left of (1) occurs with the same mass on the right.
Sum over a. One may keep a finite index of repeated copies of a
coarse record and apply this proof separately to each copy.
Neither the upper-trace order nor the identities of witnesses need
to be counted. A coarse record including the entire h cannot be
used to claim uniformity on a nonempty B.

Two independent checks of (2) apply directly to new prescriptions.

* A fixed set of direct tag cells depends only on addresses.
  Removing the same subset from B on every extension preserves (2).
  Fixed cells outside B have no effect on the subtraction. For the
  Direct rule, first exclude the chain class, as in DirectGate.read.
* Given a fixed computation f, the list queryList h f and its
  result are unchanged if h' agrees on that list. Induct on f.
  At a query the first answer agrees, hence the same continuation
  is used and the remaining list is the old tail. This covers
  repetitions, failures and empty traces. For keptScan the input f
  itself is fixed once the normalized triples are fixed. The raw
  table and replies at the earlier scheduled leaf reads suffice by
  TopReplay.evalList. Prove these are fixed before applying the
  list argument to scan. Never assert this for an arbitrary program
  chosen after looking at the unexposed fill.

## Active and inactive owner prescriptions

Here is an additional stability fact for the selector in
[NonceSupport2752](NonceSupport2752.md). Within a coarse cylinder fix
E. Write S(T) for the **set** of all readings satisfying OnSupport
at ordinary vector T and U(a) for the set of coordinates of all
degrees of its present ranks. Suppose that whenever two eligible
successful readings have equal projected data on their common
support, their present sets are equal. This is the presence part
of the comparison in 2.1.6, for the same E. If a ∈ S(T) and T'
agrees with T on U(a), then

    S(T') = S(T).

Indeed a ∈ S(T') by substitution. For any b ∈ S(T), both a and b
match T on the intersection, hence U(b) = U(a). Therefore b also
matches T'. The reverse inclusion uses T' in place of T and the
same a. This proof compares eligible shots with possibly distinct
keys and digests. It requires no comparison on absent coordinates.

Consequently if the selector is a fixed function of this set it
returns the very same reading. In Lean factor selection through
the predicate on Reading p, use funext and propext on the two
membership implications, then proof irrelevance on nonemptiness.
The equality does not follow for an arbitrary choice function
allowed to inspect T separately. With fixed selection the observed
lists, picks and Nodup tests are unchanged. Thus active stays true.
The retained projection must still imply equality on U(a), including
the child inputs for each half. This is a physical read obligation.

For an inactive place use full ordinary vector equality obtained
by retaining the recorded low ring inputs and genuine quarter
tuple as in inactiveVector. Then S(T') = S(T) directly, including
the case of no successful reading. In particular a successful
reading discarded by a duplicate test remains discarded. Thus
activity at every place is unchanged and extraRecorded, defined
by inactive places, is unchanged. This reasoning uses membership
in the original mask at h to prove activity at h'. It never assumes
the target already retained those cells.

Finally check that each additional visit list, fixed set and
release determinant used by the final mask depends only on the
retained data. The local selector argument does not by itself
establish this, constancy of E, preservation of the source live
bit, the coarse physical law, or the same-environment comparison
for arbitrary completions. If only the two-usable-draw comparison
is available, it must first be extended to the tested cylinder
or replaced by a proof of (1) after summing the latent choices.
