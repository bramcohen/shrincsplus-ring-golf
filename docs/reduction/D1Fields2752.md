# From integer anchor bounds to D1 moments at 2,752

## Choice of representation

Use one function X(z,b) of class z and anchor b at each width and
date. Its unit is 2^−256. A bound for all the required anchor charges
is the only price premise. The class costs and profile coefficients
can then be computed directly, with no new table of rounded costs.
This is useful even if two dates have different anchor plans.

## Numerical check

Run d1_fields_2752.py on synthetic anchor values, or add --real to
regenerate all 129 anchor computations of d1_anchors_2752.py. Across
dates 9 through 28 this covers 1,500 rows, 93,000 class charges and
25,500 digits. Both the synthetic check and a replay using saved
anchor outputs agree with the rational generator, down to the last
unit of each ceiling. The check uses the actual amplitude, pooled
weights and degree multiplier. This validates the conversion and
does not prove the input anchor bounds.

## Proof

For class z = (c,h) and load q, take l,r from bracket. Let (x,y)
be the numerator and denominator of blend in D1Round2752, and put

    N = 2^64 den(u,q,c) x
    D = u^q y
    K(z) = (N+D−1) div D.

Here u > 1 and c ≤ q ≤ r, so D is positive. Euclidean division gives
N+D−1 < (K(z)+1)D, hence N ≤ K(z)D, including at N = 0. Therefore
Round2752.sound bounds selectedPrice times 2^320 by K(z).

The class set in GroupIndex is definitionally classPairs. The rate
summary has numbers q−c, c−h, 0, h at prices 1, 2, 4, 8. Eliminating
the zero power and the unit factor shows that profileWord at lane
width 640 is exactly fullProfile. Thus fullSound at scale 2^320
supplies both the room and fields requirements of MomentFields
when given the exact rate and amplitude ratios and a successful
fullAudit. The audit includes degree zero. Its result uses 352-bit
digits in descending order, independently of the 640-bit lanes.

The small kernel example uses q = 4 between anchors 3 and 5. The
only positive cap is at (0,0), so every coefficient of the resulting
profile is positive. Scaling by 2^−128 and taking rate 1/2048 gives
five unit ceiling digits. The all-zero output must fail the audit.
This example checks the arithmetic independently of any claim about
the physical anchor charges.
