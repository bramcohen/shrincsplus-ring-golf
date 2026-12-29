# Corrected Walk targets in final-stage units at 2,752

Use the refined table of [WalkBill](Uniform2754WorkerThreeWalkBill2752.md)
and the integer comparison of [WalkBudget](RetainWalkBudget2752.md).
For q=t+1 let U be 2^192 times the stage-seven row unit, d the width
denominator, and A the product of widthAtom and the pooled coefficient.
For width allowance T define the target score by

    M = floor(T d U / (10^9 A)).

The division is natural. Multiplication back by the divisor always
gives at most the dividend. Summing across widths proves the joint
comparison without evaluating any individual rational prices. It
suffices to bound each grouped score by its M. This also permits
using an upper estimate strictly smaller than M.

The [conversion check](scripts/RetainRefinedCaps2752.py) rescales each
published upper numerator by deck(u,7,q)/deck(u,1,q) as an exact
fraction. Even rounding M down to its leading 48 bits covers each
rescaled upper numerator. The smallest relative margin is about
7.50926 times 10^-13 at load 22, width 32. The check compares budgets
only. A proof about the published upper numerator does not by itself
bound the score after the six upward roundings.

The corrected 69 prices sum to 113464697411 ticks. At loads six and
nine the width sums are 232209 and 32801051, one tick above the
respective joint ceilings of the small forward trials. Adding the
three separate small suppliers gives 114847216979 ticks, or
114.847216979 micro-units.
