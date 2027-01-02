# Only active ordinary roots need selection (staging)

Let U = A ∪ R exclude L.first. For a fixed flag vector f and
counts n(t), define raw H and discounted H' at t ∈ U by

    H  = (readSlot K P I t (f t)).fee / K.cost
    H' = (readSlot K P I t (f t)).excluding K.u (n t) / K.cost.

At t outside U put both equal to the sum of all original costs
at t, with unit donor on its sites. Assume nonnegative original
site prices p, and the active selection bound at the raw H only
for t ∈ U. Then L.model.Hyp H p holds. Use L.hyp. Off U a donor
product is one and the restricted sum is bounded by the full
nonnegative sum. This covers the distinguished slot without
needing the first monomial price to be a selection constant.

For the discounts off U use equality, leaving the full price
unchanged even if some site deductions are positive. On U apply
rootDiscount with the same truncated site bound and a deduction
of at least n(t) on each site. The only additional support test
on monomials is zero coefficient on an empty monomial if present.
Apply Hyp.discount for nonnegative q ≤ p. In the final products
over A and R each H' reduces to its stored excluded charge.
Thus dummy roots cannot contribute to the numerical result.
