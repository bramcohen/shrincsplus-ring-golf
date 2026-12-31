# Middle probes by pairwise transport of winning mass

For 9.5.2.2 and 1.1.1.13.7.20. Use the namespace of
[Probe](../../src/Uniform2754TransportBottomDriverProbe.lean).
The input can be a separate coupling for each pair of adjacent
assignments. There is no simultaneous choice of one destination
at every point of the entire box. Only the mass of the currently
winning request must transfer.

## Local inequality

~~~lean
theorem mass_average {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (p : (D → Label) → D → Label → ℚ)
    (pos : ∀ x ∈ box E, ∀ j a, 0 ≤ p x j a)
    (move : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      p x j (x j) ≤ p (Function.update x j u) j (x j)) :
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j)) ≤
      (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling
~~~

Distribute the products and exchange the outer sums to fix j.
Write B for box E, A for allowed E j, w for weight E and b for
atom E j. On B × A use the involution

    (x,u) ↦ (y,a) = (Function.update x j u, x j).

Indeed x j belongs to A by membership in the box, and y belongs
to B by checking j and the remaining coordinates separately.
Updating y at j by a restores x by function extensionality, and
y j = u. Thus Finset.sum_bij applies with the very same inverse.
At every pair use transfer, move, positive and limits to get

    w(x) b(u) p(x,j,a) = w(y) b(a) p(x,j,a)
                       ≤ w(y) ceiling p(y,j,a).

Summing the left over u removes b by sum_atom. Reindex the
right by the involution, then enlarge A to all labels by
nonnegativity. The ceiling is nonnegative by exact_limits as
in ReaderPartialProbe2752. Pull it outside and sum over j.
An empty D gives two zero sums directly. Excluded guesses are
allowed on the right even though they can never win.

## Sufficient local comparison

At a fixed context and step let K x be a rational probability
on a finite lift space Y. Use zero weights for incompatible lifts.
Let r x l be the projected probe at lift l, with value none
when the step is inactive or does not select a hidden variable.
For each j,a take p x j a to be the sum of K x l over lifts
with r x l = some (j,a). This makes the inner sum on the right
the probability of a nonempty probe and the one on the left
the hit probability. Each lift contributes at most once because
r is a function. This includes distinct physical slots with
equal label values.

For a fixed x,j,u and y as above it suffices to supply a finite
nonnegative rational matrix F on source and target lifts such
that

* every winning source l with r x l = some (j,x j) has row sum K x l,
* each column t has sum at most K y t,
* every positive entry from such a winning row has
  r y t = some (j,x j).

Sum the row equations over just these winners. Interchange the
sums. At any other target probe the inner sum vanishes by the
support implication. At a matching target, enlarge to the full
column by nonnegativity and apply the capacity bound. This gives
move. No preservation of a nonwinning guess at x is needed.

In particular use one coupled random seed for this pair, with
the two correct marginals, by summing its weights according to
the two lift outputs. The seed space may change with the pair.
ReaderVisibleGrants2752 §§4–5 at `f9d7b4b2d` supplies the support
implication given the common visible record, scheduled replies,
background and adjacent physical replay. Use the same background
restricted separately to the two free complements. For unchanged
variables couple their full replies identically. For the varied
variable use its own conditional law on each side. The two
marginals follow by summing the unused independent draws to one,
provided the conditional factorization of ReaderPoolLaw2752
holds. An arbitrary coupling of already visible words would not
give the implication. Equal box masses alone do not imply move.

## Assembly

Take the finite contexts before lifting, with the erased positions
as D, their fixed other labels as exclusions and the scale a(c)
of ReaderPoolLaw2752 §6. Retain only positive scales and the
given positive allowed box weights for normalizing K. A dummy
inactive context has empty D. In each class the projected mass
at x is a(c) times weight E x. Multiply mass_average by a(c)
and sum. Use the hit upper bound and live lower bound of
ReaderMiddleProbe2752 §§1–2 on each lift. Reindex by the
destination marginal and sum over the finite step indices as
in §3 there. This gives the same readerGamma because it is
definitionally ceiling. There is zero additional security cost.
The proof needs neither a product over all box points nor
compatibility around cycles of adjacent edits. No checking-time
saving is assumed. The normalized execution bridge and physical
marginal are still separate inputs.
