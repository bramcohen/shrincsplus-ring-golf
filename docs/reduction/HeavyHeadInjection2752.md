# Reusing the interior donor inequality at the first root

Use RootElim.Model.donors (InteriorBandDonors) with the one-root
model on the actual numbered site type. Set B=1 since the edge
function is already in probability units. Take Mon to be exactly
the support of v.coeff, κ=v.coeff, δ=v.edge, Y empty, and assign every
site to root zero. For its auxiliary Hyp take P=a=1 and H the sum of
coefficients. The selection inequality is then just inclusion of a
subsum of nonnegative terms. The fee passed to donors is the actual
v.H, independent of this auxiliary bound.

For R and S⊆R as in [HeavyJointHeads](HeavyJointHeads2752.md) let
K=R∖S. Expand acquire and swap the matching and monomial sums.
Discard zero coefficients. At m retain matchings with tails in m.
Extend each partial f by none outside R. Its support is exactly K,
its image is contained in m and distinctness is unchanged. The
extension is injective by restriction to R. Its product on K equals
edges on R since every omitted factor is one. Enlarge to all
injections on K by nonnegativity. This yields exactly the left side
of donors with weight w(m)=v.coeff m times the product of the full
deducted prices on m. Thus the direct discounted cap and the residual
interior inequality of §6 suffice for jointHeads with increment u+d.
The residual inequality is needed for every subset of named heads,
including the empty subset. For the triple branch every donor is
direct, so only the empty subset survives.
