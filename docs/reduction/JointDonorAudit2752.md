# Ordinary subset prices and the sum versus maximum issue

At a post-first early slot, earlyCoeff sums the entries representing
one marker support. By contrast Sieve.Later.coeff takes a supremum
over that shape. For arbitrary lists the desired comparison fails.
For example two entries ([1],1) and weight denominator one give two
versus one on a singleton of weight one. The following argument uses
the actual polynomial. It justifies changing the extraction coefficient
to the layout upper coefficient.

## One matching entry

Let T = polynomial K q c. Assume antichain id m and m.card ≤ 4. Then

    earlyCoeff K q c m ≤ Sieve.Later.coeff K.weight T (shape id m),

and if the left side is nonzero, shape id m belongs to keys T.

First bound the length of the list passed to resolve. The two high
levels at 128 and 64 branch at most five ways each, since the length
budget starts at four. Stopping early adds just one term. At a leaf,
choose returns zero or i+1 for i below the remaining budget. For
d≤4 the small list has at most 1554 entries, since cwr on six values
at length k has at most 6^k entries and 6+36+216+1296=1554. The
d=0 case contributes one instead. The cwr bound follows by induction
on fuel, partitioning words into those beginning with the first
symbol and those avoiding it. Hence split adds at most 38850 entries
from the empty start, below 2^20.

Induct on fuel f to show msort returns nondecreasing keys for a list
of length ≤2^f. The alternating halves have length ≤2^(f−1) at a
nontrivial step. Their sorted lengths sum to the original length by
sort_perm. Merge with this much fuel preserves ordering by removing
the smaller head each time. In resolve's right fold, the result on
each sorted suffix has strictly increasing keys and its optional
key equals its first key or none for empty. Equal keys replace the
head, different keys prepend. Thus T has no repeated key. No general
injectivity of the base-five encoding is needed.

Any two representing weight lists have equal counts at **every**
natural number by Words.represents. Hence they are permutations
and the sums of 5^(log₂ w) are equal. The filter in earlyCoeff
therefore has at most one entry. For a singleton use vector_eq
and coeff_ge. For the empty filter use nonnegativity. This also
proves membership in family for every positive supported early
term, using its grid validity and antichain test. The implication
is one-sided, sufficient in the record bound.

## Selection test without enumerating site prices

Run python3 -I -B docs/reduction/scripts/JointDonorAudit2752.py.
The SHA256 covers stdout. The script examines all 204 distinct
(q,coverage) pairs in the reference schedule. It checks the 86826
term contributions to the empty selection tariff and 87834
nonempty selection rows against 18962 retained packed rows.
The respective row counts by selection size are 1632, 7344,
22638 and 56220. This is an algebraic check on expansion and tariff
in the reference routines. It assumes the combinatorial expansion
upper bound and does not check the Lean tariff generator itself.

Write Y for the eight marker numerators, U=65536 for their unit,
A=2^25 and P=2^20. For the empty selection retain factors of kinds
6,7 and replace the product of d remaining factors by the mean of
their d-th powers by AM-GM. The denominator 12 accommodates d=1…4.
With no remaining factors the multiplier is exactly one. This is
the fee table checked by the script. Include D and O to get the
rounded numerator h in Fold.price.

For a fixed nonempty selection J of size k remove one occurrence
of each chosen kind from every contributing term. For the remaining
factors use the maximum Y in each group 0…3, 4…5, 6, 7. Scale each
coefficient by COMMON^k divided by the product of the chosen SHAPE
entries. The check verifies coefficientwise domination by a single
retained row, and verifies the evaluated digit bound even at U in
all coordinates. Thus unpack_max bounds every residual polynomial
for all physical prices simultaneously. If s is the chosen integer
root scale, then

    unpack_max · (A P)^k ≤ h · COMMON^k · s^k.

Reinsert the selected factors. The original fixed-selection
numerator is at most h times the product of
Yᵢ SHAPEᵢ s/(A P). Each actual donor rounds this factor upwards
in units 1/A. Direct and outer singletons use their own explicit
ceilings. The empty selection uses h directly. Dividing by
WEIGHT·U^4 and rounding the fee up proves the four numerical
inequalities used by priced_sel.

## Discount

Use the actual maximum M of site numerators before introducing
artificial floors in Y. A positive ordinary monomial is nonempty
(the early expansion audit checks this, and the tree induction and
singletons give it at late slots). For M>0 replace every site p
by (p−32d)₊. On any one factor this decreases the product by a
ratio at most (M−32d)₊/M, since p≤M. Other factors do not increase.
A zero original factor already gives zero. Apply the same comparison
to every subset sum and round the discounted fee up. At M=0
everything vanishes directly. This is Hyp.discount with cap M/32,
and it applies even with artificially floored donor inputs because
the discount uses the physical sites. The first root is handled
separately by ranked payment.
