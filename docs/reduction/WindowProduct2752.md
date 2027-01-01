# A common transition proof for block prices

Use the order of [BlockFoldGeneric](../../src/Uniform2754BlockFoldGeneric.lean)
and the state convention in [BLOCK_STATE](../BLOCK_STATE.md). I checked
the generic draft at 02dadc7c and the carrier instance at 633220a2.
The shared library abstracts monotone operators. A fixed linear map
is a stricter requirement.

## A necessary distinction

For one entry and two possible exits let the two allowed local windows
give rows (1,0) and (0,1). The exact answer at continuation (x,y) is
max(x,y). It is 1 on each basis vector and 1 on their sum. Every fixed
linear row matching the first two answers gives 2 on their sum.
Taking the maximum separately in each column also gives 2. This is a
counterexample to a general fixed-matrix claim. It does not show that a
specific tariff lacks a dominant row.

**Compute the row products first.** Use one tariff matrix per width and
kind with rows indexed by (entry, local window). For each continuation
compute all row values, then take the maximum within each entry. Only
the value vector crosses the boundary. An ordinary product of selected
matrices is exact if selectors are computed backward with that same
continuation. If choices must be shared across entries, independent
selection gives only an upper bound and can change the bill.

## Exact interface and proof

The following specification uses finite types for the bounded reachable
states and local menus. For different menu sizes enumerate legal choices
by a common nonempty type with repetitions. A terminal exit can use an
explicit zero row when that is the required semantics. Never add an
unauthorized action just to make a menu nonempty.

```lean
open Uniform2754.BlockFold
variable {S A B : Type} [Fintype S] [Fintype A] [Nonempty A]
def rowValue (M : S → A → S → ℚ) (V : Vec S ℚ) (s : S) (a : A) : ℚ :=
  ∑ t, M s a t * V t
def best (M : S → A → S → ℚ) : Kernel S ℚ :=
  fun V s => Finset.univ.sup' Finset.univ_nonempty (rowValue M V s)
theorem best_mono (M : S → A → S → ℚ) (nn : ∀ s a t, 0 ≤ M s a t) :
    Mono (best M)
theorem step_iff (M : B → S → A → S → ℚ) (b : B) (F G : Vec S ℚ) :
    Step (fun j => best (M j)) b F G ↔
      ∀ s a, rowValue (M b) F s a ≤ G s
theorem exact_selector (M : S → A → S → ℚ) (V : Vec S ℚ) :
    ∃ pick : S → A, ∀ s, best M V s = rowValue M V s (pick s)
```

For monotonicity multiply each pointwise inequality by its nonnegative
coefficient and sum over exits. Each smaller row value is at most its
larger counterpart, hence at most the larger maximum. Taking the
smaller maximum finishes. For step_iff each row is at most its maximum,
and the maximum of a finite nonempty set is at most every common upper
bound. For exact_selector take a maximizing action separately at each
state, using finite attainment and choice. No decidable equality on
the original history space is needed.

For a suffix represented by V, group every legal arrival and thinning
outcome by its actual successor t. Define M s a t to be the sum of the
tariff weights in that fiber. Distributivity gives the old weighted
sum exactly, including all multiplicities. In particular s.live+e+l
is the pre-thinning population. The exit uses survivors and the new
flag. Include a constant coordinate fixed at one for an additive pad,
or equivalently keep an explicit constant term. Apply ceilings at the
specified operations. A ceiling division inside a sum cannot in general
be moved outside it.

Start from the seed and process the list in the order of foldVal,
which applies the head first. Induct on the remaining list. Select
maximizers for the current vector, replace the first step by the selected
matrix product by exact_selector, and apply the induction hypothesis
to that result. The empty product is identity. Thus the computed
sequence of selectors realizes the exact adaptive value. For a rounded
certificate check every competing row by step_iff. Checking only the
selected row is insufficient. Use reach_append for checkpoints and
fold_bound_via with the projected entry weights. In particular do not
reverse the Terminal list [6,5,4,3,2,1] again.

## When two histories may share an entry

Let π map histories to stored states. Require the seed to factor through
π. For each pair of histories with equal projection, require matching
legal rows in both directions with equal coefficient sums on every
successor fiber, including equal pad. Equality of menus as sets of
projected rows suffices. Induct on the fold length. The continuation
is constant on each fiber by induction, so the grouped dot product agrees
for matching rows. Taking both maxima preserves equality. Multiplicity
of distinct actions giving the same row is irrelevant to a maximum.
Multiplicity of outcomes within a row is essential to its sum.

For a concrete obstruction take [IncompleteBlockFold.seed](../../src/Uniform2754IncompleteBlockFold.lean)
with virt constantly one. Cuts (k,a,u,c,d) = (0,0,1,0,0) and
(0,0,0,1,0) have identical live count and identical entry degrees
(k+a,u+c+d) = (0,1), but seed values 1 and 0. Thus collapsing all older
ages to their total cannot work uniformly, even before the first step.
A reachability restriction could exclude one cut. A projected envelope
would require a fresh bill. Carrier likewise uses Rolling.Census, and
lateKernel reads a full successor Window. Do not silently interpret
inherited ages as newly chosen follow-alongs.

## Rounding certificate

For a nonnegative rational x = n/d, d positive, choose a power of two
scale δ with 2^49 ≤ x/δ < 2^50 for positive x. Compute
m = ⌈x/δ⌉ by integer ceiling division, handling negative exponents by
shifting n. Emit zero for zero. When m = 2^50, halve m and double δ.
The decoded value y satisfies x ≤ y < x + δ using the original δ,
so y ≤ (1+2^(-49))x. At unsigned transitions with exact dot products
and one such rounding per coefficient, a chain of r transitions grows
by at most (1+2^(-49))^r on a nonnegative seed. This follows by induction
using monotonicity and positive homogeneity of the maximum of linear
forms. Count additional rounding sites separately. This estimate does
not cover signed cancellation or arbitrary additive ceilings.

For signed tariff construction round positive contributions upward and
subtracted magnitudes downward as in signedUp. Prove the exact combined
coefficient nonnegative before using best_mono. If a signed combination
acts directly on an approximate continuation, it needs lower bounds
on the negatively weighted coordinates too. The scalar upper-vector
proof alone cannot justify it. For lateKernel use its own cdiv_mono and
pad proof. Retain the existing numerical caps until all rounded totals
are checked.
