# Exact expectations on atom lists (6.2.2.13)

Write S X F for the sum of F over the list X with multiplicities.
Say a rational functional P on atom tests has representation X,D
if D * P F = S X F for every F. No division by D is needed.
For X = rankToken b t r and D = radix b * 16 the represented
functional averages F (rankAtom b t y r z) in independent y,z.
Indeed multiplying each finite average by its cardinal gives
the finite sum, and finRange lists each index exactly once.

If P and Q have representations X,D and Y,E, respectively,
then F ↦ P (fun x => Q (fun y => F (combine x y))) has
representation cross X Y, D*E. Apply the outer law first,
distribute E over its sum, then apply the inner law pointwise.
This works for arbitrary observations including equality of mask
and survivor count, even with repeated equal atoms. Iterating
from evaluation at (15,0,1) on the left and adding one copy on
the right gives exactly copies X n with denominator D^n.
A sum of functionals sharing a denominator is represented by
concatenation at that denominator. In particular the four enabled
arrival choices are summed, with no extra factor of four.

## Census at c57e5fe4

Group | modules | lines | bytes
---|---:|---:|---:
Local rows | 46 | 3299 | 136635
Prefix | 5 | 348 | 14400
Staging | 8 | 586 | 24821
Extraction | 18 | 1299 | 52152
Total | 77 | 5532 | 228008

At the preceding 3.259 seconds/module proxy the total is 250.943
seconds. It is a planning estimate only. Allow another 30 modules
at 3500 bytes each to reach 333008 bytes and 348.713 proxy seconds.
This leaves 16992 bytes to 350000 before any production generator.
Integration and actual kernel checks remain open.
