# One exact denominator for all seven starts

Follow section 3 of Uniform2754WorkerThreeWalkBill2752. Let α(1)=1
and α(b+1)=α(b) stageUnit(u,q,b) through step six. Use the existing
merged forward evaluator. Multiply the **weights** of the young
entries by α(b), leaving their packed admission words untouched.
Each extracted coefficient is therefore multiplied only after
decoding. Use radix merging without the rounded division. This
saves six roundings while increasing the sizes of intermediate
integers. Above the two-limb limit the existing pointwise fallback
is exact. At the first step the new raw mass must therefore equal
the existing pre-rounding mass. Check the denominator independently
as the product of the six stage units.

At step b use the table value divided by α(b) times populationUnit(b).
The product is constant by the deck recurrence. On a continuation
the merged emission has value equal to the old population on its
ordinary predecessor plus α(b) times the ingress. This follows by
linearity in batch weights and the existing single-entry checks.
Substitution proves the forward invariant directly. The direct
start at stage seven consequently contributes α(7) times its
numerator. To pass a width target M it suffices to check the
exact score at most α(7) M, with no rounding in this comparison.
