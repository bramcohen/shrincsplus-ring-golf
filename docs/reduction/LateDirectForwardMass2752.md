# RP-2. A forward mass certificate for the early blocks

The early-block cut also has a certificate
that needs no table of intermediate upper
page values. It uses the same covered state
family and true page-eight upper bounds.
The alternative pays an explicit allowance
for page rounding and checks the original
root numerator.

## Exact row form

Fix a degree and a width. Let x_b(s) be the
true block-b value in units of M = unitSize n
on a covered state s. These values are
natural because advance returns a multiple
of M. In the positive-sum form divide the
continuation coefficients by that block's
Packed.scale and let A_b(s,t) denote the
result. All coefficients are nonnegative.
The exact quotient comparison says that
x_b(s) is the least natural upper bound on

    c_b(s) + Σ_t A_b(s,t) · x_(b+1)(t),

where c_b(s) = (I_b(s)+12)/M. This follows
from the equivalence for every proposed
natural tick, so it accounts for both
original upward divisions. For b < 8,
I_b(s) is zero.

Consequently x_b(s) is bounded above by
that affine expression plus one. The
additional unit covers the final ceiling
in the exact divided form. It is an upper
allowance and is not added to the actual
process.

## Push the root weights forward

Give the roots their unchanged integer
weights choose(n,r)·(u−1)^(n−r), and let
m_0 be this nonnegative measure on states.
Use

    m_(b+1)(t) = Σ_s m_b(s) · A_b(s,t).

The support lies in the proved next-page
family by closure. Multiply the row
inequalities by m_b(s) and sum over s.
Interchanging the two finite sums shows

    Σ_s m_b(s)·x_b(s)
      ≤ Σ_s m_b(s)·(c_b(s)+1)
        + Σ_t m_(b+1)(t)·x_(b+1)(t).

Iterate through b = 0,...,7 and bound the
last term by the page-eight frontier
values. A certificate can therefore
check one rational expression against
the original numerator divided by M.
This gives the same consumer bound if
the additional rounding allowance fits.
Since the early invoices vanish, each
early constant contribution is exactly
(1+12/M) multiplied by the total forward
mass of its page. The first page has
total mass u^n by the binomial theorem.

If the forward weights are upper tables
instead of exact masses, check each
nonnegative push using the previous
upper table. The same induction gives
bounds on the true masses. Every remaining
summand, including the frontier values,
must be nonnegative. Zero destinations
may stay absent only if the check and
its transition coverage prove their mass
is zero.

## Work and coverage

The exact coefficient denominator can
be kept common within each page. In a
forward integer implementation use the
product of the earlier page denominators
as the common mass denominator and push
only natural numerators. This avoids a
rational normalization at every edge.
The product may be much wider than the
backward tick fields. Directed rounding
of the forward masses to a smaller
common scale is a possible upper-table
policy with a separately checked excess.

The frontier still uses real upper
values. An uncovered Covered marker is
not a valid frontier input. Keep the
same guard or fallback obligation from
the early interval plan. For a fixed
degree and the same support, the forward
and backward variants traverse comparable
positive coefficient terms; avoiding
intermediate page witnesses does not
automatically reduce kernel time.

This is an alternative to the exact
backward early cut and overlaps its
potential source savings. It spends no
change to the advertised claim if the
original numerator check passes. No
numerical slack, source saving, or kernel
acceptance is claimed by this proof alone.

## A separate rounding screen

For the 66 existing load bounds in
LateDirectReady7 through LateDirectReady28,
integer comparison gives

    N ≥ 2^h · M · u^n,

with h = 109, 107 and 105 at widths
16, 32 and 64 respectively. This compares
the original numerator to the root-only
one-tick allowance. It does not measure
slack after the frontier term.

A checked upper bound R_b on the sum of
each normalized coefficient row gives
total m_(b+1) at most R_b times total
m_b. Thus only the product bounds
on R_b are needed to price the accumulated
rounding part. The row sum can use the
continuation calculation at a page with
every entry one and with the exact
normalization. It needs no candidate
continuation data. For a crude example,
if all eight row sums are at most 2^14,
the total rounding part is at most
2^102 · M · u^n in original numerator
units, using 1+12/M ≤ 2. This is a
conditional estimate. It neither proves
such a row bound nor establishes the
combined frontier and rounding check.
