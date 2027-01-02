# Both profile bounds from the word count (6.2.2.13)

Write n = M.n, N = size K M, F = forced M and

    volume M c m = n * (16*n)^(c+m+F) * 4^m.

For c < M.k, m < N, n > 0,

    theorem volumeFits (K : Consts) (M : MaskIn) (c m : Nat)
        (hn : 0 < M.n) (hc : c < M.k) (hm : m < size K M) :
        volume M c m < 2 ^ stride K M

The exponents are bounded by M.k+N−2+F and N−1. Both bases
are positive, so monotonicity followed by the strict log2 bound
proves this. Volume counts n targets, one of 16n turn and rank
choices per token and at most four dates for each ordered extra.
Restricting exits and dates can only reduce this count.

For any profile v with multiplicity at most n and sum of the
two counts at its forced position at most 16*n, show

    theorem seedFits (K : Consts) (M : MaskIn) (v : Profile)
        (hn : 0 < M.n) (hk : 0 < M.k) (hs : 0 < size K M)
        (ha : 0 < M.after) (hv : v.2 ≤ M.n)
        (hp : M.force ≠ 0 → pairSize v M.force ≤ 16*M.n) :
        seed K M v < width K M

Here pairSize adds the two coordinates of the profile at that
index with zero default. At B = 2^stride the linear factor a+bB
is at most (a+b)B. Without a forced position use 1 ≤ B. Thus
the seed is at most volume M 0 0 times B, strictly below B²
and hence below B^(after+1). The estimate needs no numerical
table for the stride, even for the largest book.
