# First-strip degree floors for loads 6 through 19

## Approach and estimate

The terminal tariff in §4 of Uniform2754WorkerThreeWalkBill2752 needs
zero front coefficients below degree 2 at loads 6 and 7, and below
degree 1 at loads 8 through 19. The first strip alone suffices.
Running scripts/RetainFrontFloor2752.py enumerates 3,962 candidate
roots across 64 parity intervals. None admits a policy path within
budget, including the eight intervals with budget one.

## Proof

Fix a slot d < 4, load q in that range, b arbitrary and k = q − b
using natural subtraction. A grouped row uses r ≤ min(4,k) and
0 ≤ t ≤ min(r,k−r). Hence μ = r+t ≤ min(q,8). For either strip let
N be its root with k = μ = 0. Write A = 2^d − 1, B = 2^d and
M = qA + min(q,8)B. The actual root is N − 2(kA + μB).
Check L = N − 2M > 0. Since kA + μB ≤ M, the root equals
L + 2i with i = M − (kA + μB) ≤ M. The window definition gives N ≤ 512.

Use the seven first levels and the support word of WarmDemand2752.
For the near strip check degree budget one at q ≤ 7 and zero otherwise.
For the far strip at q ≤ 7 check budget zero. The test shifts the
support word right by 2(L−1) and intersects it with the word having a
bit at 4i for each i ≤ M. Check that this gives zero. Indeed the mask
for zero positions is zero and adjoining one position replaces x by
1 + 16x, preserving the indicated bits after shifting by four.
Thus at every possible root the encoded support bit is clear.

Here the input rows E may be arbitrary. Induct on the list of levels,
then the degree n, to prove that absence of any path of length ≤ n
forces the whole output row to vanish. The empty list returns zero
away from root zero. Root zero and a stop both give a length-zero
path. A single choice has zero output at degree zero and otherwise
prepends one step to any contributing child path. For a series at
index j with n degrees left, exclude paths of length ≤ n+j. Its term
from the next level vanishes by the outer induction since any child
path of length ≤ n extends by j. The recursive term at j+1 has one
less degree left and the same bound, so vanishes by induction on n.
All scales, sums and degree pushes preserve zero. This proves the claim.
By WarmPath2752.of_path the clear bit excludes all such paths.

The seven credits are positive and the bound 521 covers the root
and list length, so the cooked strip equals this output. The far
strip additionally pushes once, giving zero at degree zero without
any test, and at degree one from the far budget-zero test.
Adding the strips and taking the finite maximum preserves zero.

## Kernel cost

Use one small cap literal per load and identify it with the original
cap separately. The 64 tests use seven levels each, with only eight
requiring the second phase. Each mask has at most 198 positions
(19·7 + 8·8 + 1). Keep the tests separate from the general proof
and use bounded declarations. No cooked vector, suffix, coefficient
product, or loop over roots is evaluated in the kernel.
