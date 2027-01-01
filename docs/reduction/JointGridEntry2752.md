# Exact address in the profile grid (6.2.2.13)

    theorem gridEntry (n W E A k s c m : Nat)
        (hs : s < W) (hc : c < k) (hm : m < n) :
        (gridAll n W E A k s).getD (c*n + m) 0 =
          s * E^c * A^m % W

The seed bound cannot simply be dropped. With n=k=W=s=1, c=m=0
the stored entry is 1 and the reduction is 0. In the intended use
s is a multiplicity times one linear factor at most, with after ≥ 1
and both coefficients below the digit base, so s < W.

First show that gridRow W A n s has length n. At address m below
n it returns s*A^m % W. Induct on m varying n and s. At 0 use hs.
At m+1 strip the head and use the bound on s*A % W. Remove the
inner reduction under the remaining product and reassociate.
Then induct on c varying k and s. For c=0 use the row result in
the left summand of the append. At c+1 remove n positions and
use the induction hypothesis on s*E % W. Again the intervening
reductions disappear under the final reduction. For profile totals
vadd is pointwise addition under getD with default zero, even for
unequal lengths. Thus a fold from [] over profiles returns the sum
of the individually reduced products, with no further reduction.
