# Two scalar sums in a short word

Trade PD refines NonceProductStride2752 independently of width
sharing. Spend 0 μG, budget 8000 B for the extra identity and
layout, high implementation risk. No measured Lean saving. Test
a 1000 CPU s target against a whole stage before adopting it.

## Identity

Fix the stage, shape and core. For each edge e let v and f be
its total and flat weights. Let a(e,t) be the top of its validated
successor in cell t. Take R = 2^144. For the scalar work only,
build once per successor

    T(e) = ∑ t, a(e,t) R^(2t).

Then form Z = ∑ e, (v(e) + R f(e)) T(e). By distributivity
the coefficients at 2t and 2t+1 are respectively the PB top
and flat sums. Since 0 ≤ f ≤ v, ∑ v < 2^59 and a < 2^76,
both coefficients are below 2^135. Reduction modulo R and
division by R recover them successively. Seven cells now require
at most 2016 bits for this part.

Keep the original full panel convolution Y, omitting polynomial
multiplications by zero. A flat-only edge still contributes to
both scalar sums and requires successor validation. When gathering
a split for cell t, take h and L as in NonceProductStride and set

    A = (Z / R^(2t)) mod R
    F = (Z / R^(2t+1)) mod R
    H = ((Y / R^(Lt+13)) mod R^h) + F · ((R^h−1)/(R−1)).

By the convolution projection lemma each digit of H is bounded
by A, so the addition cannot carry. Each projected pair A,H
equals PB's pair before applying quota shift. Moving the broadcast
past projection reduces the product to one scalar times h ones,
at the cost of a broadcast per requested projection. The term
loop still reuses each gathered bundle. The proof works at
another radix provided the new checked bounds imply the same
no-carry inequalities.

## Reproduction

Run the script NonceProductStride2752.py with python3 -I -B
first without arguments and then with `--dense`. Both runs
reproduce all 33 exact targets and the same 84-cell totals at
657f0d44e. Of 1203202 edge visits, 367577 have zero polynomial.
There are 112230 cores and 722634 requested projections. The
two original top and flat products per edge become one short
product, with the new top array built alongside the packed pages.

Single Python runs of this script used 104.92 user plus 2.28
system seconds for the original and 93.96 plus 1.50 for dense.
The dense run came first on this machine. This is no prediction
of kernel speed. In the central PB model a=2 on 112230 cores
gives (33/32)·55749.16·112230/844460 ≈ 7641 CPU s of contraction
work. The target therefore needs about 13.1% net contraction
savings including gathering. Recompute the target after width
sharing and compare both methods in the same selected layout.
This replay excludes width sharing and assumes the original PB
metadata checks, support and unchanged price certificates.
