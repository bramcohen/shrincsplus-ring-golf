# One modification in the exact product

For entries (p_i,d_i), let T be the product of p_i and let
D be the sum over i of the product with p_i replaced by d_i.
The second component of the scalar fold starting at (u,v)
is vT+uD. Induct by removing the first entry. The product
with a replacement at zero is d_0 times the tail product,
and the sum with replacements in the tail is p_0 times the
tail sum. These are the two terms from updating (u,v) to
(u p_0, v p_0+u d_0). The empty product gives v.

At a fixed coordinate the replaced product is linear in the
new value, since it is that value times the product over the
erased coordinate set. No p_i must be nonzero. Use localRates
with exactData. At each block z expand its change into the
four free and four forced terms. Each is the corresponding
front coefficient times Histories.total with the option set
at z alone and the other option everywhere none. The head
contribution is normal times T at the unique z with
z.val=(j+1)/4, which exists for j<36. With initial mass u and
v=0 we obtain preGuard as the initial mass times the normal
product and all single changes with these coefficients.

In particular a sum bounded separately for the normal case and
each free and forced case by their respective products times
a common outside nonnegative multiplier and initial mass can
be combined with these coefficients. The multiplier passes
through the finite sums. The same combination holds if each
case uses the row and column inequalities of HeavyHistorySum.
