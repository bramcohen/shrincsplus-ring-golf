# Smaller domains for the Late.direct page comparison

An approach and kernel estimate for RP-2, refining the
[shaped page proposal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2998393079347041c09e0706ef5d7903e4d90621/docs/reduction/LateShapedUpperCertificate2752.md).
Target change at the outer cap is zero μG. No independent package saving
is assumed. The shape, the checker comparison and the invoice and deck
inputs remain proof obligations in Lean.

## Proposed comparison

Use the existing SharedUpper in LateDirectSharedRun. For each load n,
let S_b contain the proposed fine and pool slots at page b, and let P_b
assign their certified upper values. Define a mathematical page X by
backward recursion. Set X_11 to zero. At page b use P_b on S_b. At every
other argument use the corresponding projection of

    advance (sharedWidth u b) b n (A b) (I b) X_(b+1).

Then the off-domain comparisons required by PageBelow are reflexive.
This includes arbitrary ages and tag fields. For each on-domain comparison
prove that replacing X_(b+1) by a lookup in P_(b+1) with zero fallback
does not change the value. At page ten the continuation is unused.
At earlier pages use detail_eq and tail_eq from LateDirectEval at the
concrete deck and the existing width and count bounds. Restrict the
equality to summands with positive coefficient. In particular use the
positive tail representation of high before comparing continuations.
An upper bound on each of two prefixes does not bound their difference.

With that locality equality, only the finite side is evaluated. Every
opening state is included, so result_le_shared applies directly after
the existing deck agreement checks. The recursive default must remain
on the proof side. Reducing it in each kernel test would lose the benefit.

For raw continuation numerator Y, positive Packed.scale D, input cell I,
U = unitSize n and target U times a natural m, the exact local test is

    D (I + 12) + Y ≤ D U m.

Use Y = 0 at page ten. This follows by removing the outer ceiling at the
multiple U m, then clearing the inner ceiling at the integer threshold.
If U m is below I + 12 both tests fail. For a common rational envelope
U h(n) X one must use m = floor(h(n) X) to certify that envelope.
This works for separate pages too and needs no particular slope.

## Additional restrictions

Start with the refined lattice domains of the linked proposal. Use
the definitions depth and shift in Uniform2754ChainLateProofSatRec.
Write J = k+x for the destination, so J is the branch index and is at
least the predecessor's k. Write up4 for rounding up to a multiple of
four. The letter b here refers to the destination page.

* For age one at b ≥ 2 and J ≤ 5 require
  z ≥ min(n−J, up4(10−J)). All predecessor ages are positive.
  Hence depth one in this range requires J + old.x + old.y ≥ 10.
  The count before rounding is old.x + old.y, except at old age one
  where old.y = 0 and the count is old.x + old.z.
* Age two requires an age-one predecessor and J + old.x ≤ 9.
  This rules out page two because page-one age one has old.k + old.x
  at least ten. At later pages y = old.x. If J+y ≤ 5, require
  z ≥ min(n−J−y, up4(10−J−y)). Indeed old.k + old.x ≤ J+y.
  The previous restriction on old.z gives this lower bound since both
  arguments of the minimum decrease with the sum. Rounding old.z up
  and capping at n−J−y preserves it.
* Age three at page two has z = tz = 0 since old.y = 0.
  At pages three through ten impose y ≤ 5 instead. An age-two or
  age-three predecessor there has old.k + old.x ≤ 5, and y = old.x.
  Page one allows a larger sum at age three, hence the exception.

The pool domains and the original count, tag and capacity conditions
remain unchanged. These arguments only use the destination of a retained
summand. They do not justify dropping any positive term outside the
original shape without the linked closure argument.

## Reproducible slot estimate

The following are exact counts of candidate slots, measured by summing
the displayed integer formulas for 7 ≤ n ≤ 28. They estimate possible
work and do not measure kernel time, RSS or packed bytes.

Let h = min(n,9), M(r) = 1 + ceil(r/4), and let F(t) equal M(n−t)
for t > 5. Otherwise use

    F(t) = M(n−t) − min(ceil((n−t)/4), ceil((10−t)/4)).

This counts the allowed multiples of four and the capacity endpoint,
keeping the endpoint even when the lower bound saturates. All ranges
below are inclusive. The per-page fine counts are

    A = sum J=0..min(n,10)  4 (J+1) F(J)
    B = sum J=0..5, y=0..h−J  8 (J+1) F(J+y)
    C = sum J=0..5, y=0..min(5,h−J)  8 (J+1) (1+2(h−J−y))
    E = sum J=0..5, y=0..h−J  8 (J+1).

A counts age one. At page two only E age-three slots join A.
Later pages use B for age two and C for age three. The last tag has
one choice at z = 0 and two otherwise. With three separate openings,
three page-one tables and one common suffix at width 16, the count is

    3 (n+1 + 4 sum J=0..n (min(J,10)+1) + 2 max(0,n−10))
      + A + E + 2(n+1) + 8 (A+B+C+2(n+1)).

Sharing requires the same suffix inputs, including invoices, across
widths at each load. At n = 28 the counts (A,B,C,E) are
(1588,6736,7440,1120), giving 132,705 instead of 159,333.
Summed across the 22 loads this gives 2,194,593 instead of 2,697,129.
For the earlier count replace F(t) by M(n−t), allow y up to h−J in C
and use all three ages on page two.

As a cross-check, forward enumeration from the origins allowed all
old.k ≤ J ≤ n−old.x, capped at ten after the first step, and all
0 ≤ s ≤ min(10,J) in fine destinations. With the same tag allowances
this gave 2,191,837 slots. The formulas overcount by 1,284, 852 and
620 at loads seven, eight and nine respectively. The estimate uses
the larger analytic family throughout.
