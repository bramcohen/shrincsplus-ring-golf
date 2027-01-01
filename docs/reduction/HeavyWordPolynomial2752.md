# H2m block words and exact masks

We implement RetainedContact §8 at fixed direction word, with
an arbitrary finite rank type R and an arbitrary strict comparison
predicate below(target,helper,i). Equal alphabet words from distinct
indices are separate draws. Use the existing Read.stop, with a start
a in 0 through 4. In the distribution of d = stop, xor by the
target is a permutation. A difference at d<4 requires a≤d, fixes
d−a zeros then one, and leaves 3+a−d bits free. At d=4 it fixes
4−a zeros and leaves a bits free. This includes a=4. One can check
all 25 multiplicities by finite reduction after removing xor.

Encode one draw by its missed set and its survival exponent.
The draw misses i if i<a or d<i or (i<d and the helper is below
the target there). In particular a difference at i prevents a miss
regardless of rank. Thus containing I means d is outside I and the
rank passes all comparisons on I intersected with [a,d). For d=4
the exclusion is automatic. Assign X at d=4 and one otherwise.
Summing over direction and rank gives exactly the two terms of
U_a in §8. Each entering lane has start set {0}, each compulsory
arrival {i+1}, and each ordered ordinary arrival the set of all
supported starts. Distinct lanes have separate indices even with
identical start sets. The product across lanes of sums of U_a
expands by distributivity into the sum over functions choosing one
draw per lane. A term is X to the number of survivors exactly when
all misses contain I, and zero otherwise. Extract the h coefficient
and sum over targets *outside* that product. This is an integer
count. An empty product gives one at h=0.

To isolate M, index the signed sum by subsets J of the complement
of M and use intersection mask M∪J. For one surviving configuration
with actual common miss set A the contribution is zero if M is
not contained in A. Otherwise the signed sum is over the powerset
of A minus M. Its value is one for the empty difference, zero
otherwise by pairing subsets with and without any fixed element.
After interchanging finite sums the resulting integer is the
natural count of configurations with mask exactly M. Thus replacing
it by its natural part preserves equality. Only after this step
apply the entry tests, nonnegative fees and directed 320-bit ceiling.

## Natural evaluation and rounding

Let P(I) be the sum of the block polynomials for all target indices.
Evaluate its displayed sums and products in naturals, replacing X by
x. Use base B(I)=P(I)(1)+1. Every coefficient is ≤P(I)(1) by
nonnegativity. The existing IncompleteKronecker.kron_decode then
returns the h coefficient by division by B(I)^h and remainder
modulo B(I), even for a zero polynomial. Finite distributivity
commutes the signed inversion with the target sum. Consequently
taking the natural part of the result loses nothing.

The direction and rank denominator per block with L total draws is
N·(16N)^L. For the actual word price first multiply this denominator
by 4096^l·l!, where l is the number of ordinary arrivals. This
order reproduces FirstCover.Law.pay at af03faba05. The count
already includes all supported arrival choices. For the enhanced word
use ceil(2^320·count / denominator)/2^320. The upper error is
strictly below 2^−320. For the ordinary word keep exact division.
Use the same choice throughout a bracket. Only nonnegative factors
can be multiplied into these inequalities.


## Ordered starts and feasibility

Use the disjoint index type Fin C ⊕ (Fin l ⊕ Fin b), where b is
one for a compulsory draw and zero otherwise. Its cardinality
is C+m if b≤m and l=m−b. The three start sets are the singleton
zero, all supported i+1, and the compulsory singleton i+1.
The shift i ↦ i+1 is injective. The cap for a block transition
vanishes unless b≤m, h≤C+m, any compulsory turn is supported,
and empty support implies m=0. In particular forcing at zero
arrivals costs zero. Otherwise multiply the rounded word by
(p−C) falling l, with natural subtraction and empty product one.
These conventions follow the earlier FirstCover.Law. The updated
row at 7ffe19d081 takes matrices as input.
