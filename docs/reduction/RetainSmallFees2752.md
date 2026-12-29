# Removing low-degree terminal charges

At load six the Walk bill gives a minimum front degree of two.
The [exact replay](RetainExactSix2752.md) uses it to skip high selected
counts. A [direct count](scripts/RetainSmallFees2752.py) of the union of the three terminal supports
gives 5001 states including the direct starts. Grouping by selection
and projecting to the tariff arguments leaves 15851 keys after pooling
the low word bits. Of these, 8627 have degree zero and 4373 have
degree one. The pruning below does not require pooling.

For a fixed front table and threshold M, check that both Boolean
branches vanish on (a,h) for h ≤ a < M. In a sparse term for degree
D < M, the outer guard requires a ≤ D and the inner sum uses
h ≤ a. Either the guard fails or the left factor vanishes. Thus all
three regions of the menu give zero for any rear table. Every summand
of the row numerator contains the menu as a factor. The rounded fee
is consequently zero because the positive denominator exceeds its
predecessor. This argument applies to the original table evaluator
before substituting the factored formula.

For M = 2 only three positions per Boolean branch are needed. A
check of those six entries can therefore replace
evaluation of the tariff at D = 0 or D = 1. If any check fails,
retain the original tariff for that front.
