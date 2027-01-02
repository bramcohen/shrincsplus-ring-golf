# RP-2. Checked affine upper envelopes

The checker certifies a finite table of upper bounds
for an existing recurrence. The consumer provides
the original recurrence or a one-step inequality
for it, and proves that the list of choices covers
every original case. The checker verifies the
arithmetic and the dependency order.

## Interface and soundness

A choice has a rational constant and a list of
terms, each with a natural predecessor index and
a rational weight. Write its value at a valuation
x as A(x) = b + Σ w·xⱼ.
An instance has a state count n, a function
`choices : Nat → List Choice`, a positive natural
scale D, and natural ticks `ticks : Nat → Nat`.
Its proposed upper bound is Uᵢ = ticks(i)/D
as a rational number.

At each i < n, the Boolean row check visits
every listed choice and checks b ≥ 0, 0 ≤ w
and j < i for every term, and A(U) ≤ Uᵢ.
The single check also checks D > 0. The row
checks can instead be certified in independently
checked batches. A terminal payment is a choice
with no terms. A carry from a predecessor is a
zero constant and one term of weight one. Zero
is available even in an empty row since all Uᵢ
are nonnegative.

The pointwise consumer contract is the following.
For every i < n, either xᵢ ≤ 0 or there is
a choice in `choices i` with xᵢ ≤ A(x).
Then a successful check implies xᵢ ≤ Uᵢ
for all i < n. In particular the contract holds if
xᵢ is the maximum of zero and the choice
values. It also holds for an upper inequality with
that maximum. Strong induction on i proves the
claim. In the zero case use Uᵢ ≥ 0. In the
choice case every listed j < i < n satisfies
xⱼ ≤ Uⱼ by induction. Each w ≥ 0 permits
multiplication on the left, and summation gives
A(x) ≤ A(U) ≤ Uᵢ. Choices may repeat an index
and may omit indices. The original recurrence's
coverage proof is essential since the Boolean row
check alone says nothing about an omitted option.

For the Sieve suffix maximum, reverse the gap
indices. The candidates at one state are its
nonnegative payment choice and the weight-one
carry from the previous reversed index, with the
carry omitted at the first state. An installed list's
bound follows from the original suffix recurrence
or from a separate proof covering its actual
indices. The checker does not infer coverage
from a truncating zip of mismatched lists.

## Outward rounding

Given exact rational coefficients and already
chosen ticks at the predecessors, set
mᵢ = max(0, max over choices A(U)) and choose
ticks(i) = ⌈D·mᵢ⌉.
Since mᵢ ≥ 0, the ceiling is a natural.
It satisfies D·mᵢ ≤ ticks(i) < D·mᵢ + 1.
Thus every incoming option passes the row check
and the local rounding surplus is less than (1/D).
The proof also accepts coarser ticks, provided the
same row inequalities hold. It does not require
error bounds for the generator's arithmetic.

A fixed-width implementation can compare
D·b + Σ w·ticks(j) ≤ ticks(i)
by multiplying through by a verified strictly
positive common denominator. Use arbitrary precision
integers or check the width before packing.
If replacing coefficients by rational upper bounds,
nonnegative predecessor upper bounds are required
for the coefficient comparison. Signed components
of an inclusion-exclusion calculation need to be
combined exactly, or bounded with sign-aware
directions, before supplying a nonnegative price.
Applying upward rounding separately to every
unsigned summand of a signed expression fails.
For example (1/5-1/10) rounds summandwise to
(1-1=0) in unit steps.

## Candidate pilot and acceptance

The first pilot targets a LateWeighted date.
Its existing certificate covers the terminal
nodes and, on a block-end date, the regular
close nodes. The existing traversal proves coverage.
For each covered node the price is the natural
`rankPrice`; `quick_eq` recovers it from checked
moments. The comparison in `Node.fits` multiplies
that price by (1000,mathrm{base}^{(tmod4)+1})
and compares it with the node's unchanged credit.
So a checked upper price that satisfies the same
comparison proves the original `Node.fits`.
A first pilot can use terminal choices only. Any
further sharing needs a proved bound from the
existing price expression to the proposed choices.
In particular the signed moment expansion cannot
be used directly as a list of nonnegative weights.

The pilot must replace the existing proof at the
same entry point, preserve the original credit
inequality at all covered nodes, and report the
difference in packed bytes at the same pinned
root and checker settings. Degenerate terminal
choices provide a sound pilot even when their
kernel cost or packed size makes them unsuitable
for the whole family. The size and kernel cost
are measured separately.
