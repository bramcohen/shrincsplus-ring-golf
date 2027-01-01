# Summing compatible records

Use the notation of [RetainedContact §§1–3](RetainedContact2752.md).
Here is the exact interface for one fixed near alternative and tag.
Index histories x by the full finite type, setting the toll product to
zero on rejection. For each block put r=C+m, l=m−b, and define

    A = (p−C)_l / 4096^l
    V = 1 / (N^(r+1) 16^r l!)
    Q = (p−C)_l / (4096^l N^(r+1) 16^r l!).

Use feasible histories only, or force a zero toll when b>m. The
compulsory label has a draw but no ordering factor or additional
arrival charge. In particular when m=b=1 only V remains. For m=b=0
and p<C, A=1 still. A·V=Q by multiplication of denominators.

Let L(x) be the sum of the read lengths over every run, T(x) the
projected contact mass, and W(x) the product of the ordinary tolls,
initial exact-set mass and terminal guard power. With fixed F=β H[d]
the precise pointwise premise is

    T(x) ≤ F W(x) (∏ A) / 2^L(x).

A physical summand i has compatible contributions c(i,x), including
the sum over orders and names. It suffices to prove the row identity
price(i) = Σ_x c(i,x) 2^L(x) (∏ V), and T(x)=Σ_i c(i,x).
This keeps the mask test inside c on both sides, as required by
[HeavyReadMask](HeavyReadMask2752.md). Interchange the two finite
sums and multiply the pointwise inequality by the nonnegative
2^L(x) (∏ V). Cancel only the positive power of two. Summing gives
F Σ_x W(x) (∏ Q). Neither the tariff nor F has to be positive.

For the two exit choices the same argument applies separately.
If they coincide, averaging two equal sums leaves that sum. Otherwise
add the two estimates with β=1/2 each. This step requires disjoint
physical cases or an explicit cover of their total mass.
