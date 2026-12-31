# Hoist the geometric scale out of all pooled point sums

Use LateDirectBankSums in Uniform2754.LateProduct.Fast.Bank.Sums.
Keep R, T=R^29, L=28−d, budget, read, check, test and every original
numeric comparison. The loop change is valid even without a coefficient
bound. In particular it does not extract a digit from a signed subtotal.

## Polynomial identity

    def mom (xs : List (Int × Nat)) (k : Nat) : Int :=
      (xs.map fun p => p.1 * (p.2 : Int)^k).sum

    def hor (T : Nat) (f : Nat → Int) : Nat → Int
      | 0 => f 0
      | n+1 => f 0 + (T : Int) * hor T (fun k => f (k+1)) n

    theorem pooled_moments (xs : List (Int × Nat)) (T L : Nat) :
        (xs.map fun p => p.1 * (geom (T*p.2) L : Int)).sum =
          hor T (mom xs) L

First geom x L is the sum of x^k through L. For zero only the
constant survives, for one every term is one, and for x≥2 multiply
by x−1 and telescope to x^(L+1)−1. Exact division is valid since
x−1 is positive. Cast the finite sums into Int and use mul_pow.
Interchange the two finite sums by list induction, distributing each
point contribution at its original multiplicity. The result is the
sum of T^k times mom xs k. By induction on L splitting off k=0
this equals hor T (mom xs) L. The induction generalizes the function
f to cover the shifted tail. This includes L=0 and center zero.

For each point take the first coordinate to be c times fastTariff
at the chosen output and the second coordinate PairLite.center b R.
By the two branches of applyPrice, including zero tariff, the left
side is wrap exactly. Implement the right side by an array of L+1
signed accumulators initialized to zero. For a point (h,C) initialize
v=h and add v at k before advancing v to v*C. Stop at L or once v
is zero. The invariant after a prefix of points is that slot k equals
mom of that prefix at k. Within the loop v=h*C^k proves the update.
Finish with one descending Horner evaluation using T. Only then
apply Int.toNat. The original Sums.rate and Sums.test consequently
agree by substitution and the existing rate_eq and test_eq still apply.

Combine with W22.T5 by using the false tariff for every point and two
arrays according to w≤cap. If U is the within-cap result and V the
outside result then output false is (V+U).toNat and true is
(−U).toNat. The sign here uses the **false** tariff including its axis
sign. The pass over smaller center powers is shared. No list of giant
geometric factors is built.

## Arithmetic pilot

Compile docs/reduction/scripts/LateMoments2752.cpp as C++17 with
optimization and link gmpxx and gmp. Run python3 -I -B
docs/reduction/scripts/LateMoments2752.py with the executable path.
Use stdout only for the digest. At degrees 0,7,14,21,28 in all five
families the 33 nontrivial input-flag columns give SHA256
5344abee3057fe7a34f27e135d1e0c74ea80d6b210e12ab6015a4f1c3e0a50d0.
The remaining columns have an impossible initial reservation, either
before starts or d<2. For these every term is zero. Option --all
extends to all degrees.

The driver reconstructs the point multiplicities by the 16 projections
per alphabet word. The count at (x,y,z,w) counts words strictly below
every coordinate, by the convolution with shifts 0 through 8 in FastRows.
For queried coordinates 1 through 9 no larger shift is needed. The
base-17 digits do not overflow since 8+8=16. Counts are at most 2025.
The driver expands all eight reservation masks, charging the alternate
offer exactly in the empty mask case. At the top argument t=cap+1 and
radix variable 1 the center is 16 times the alphabet size. The budget
therefore uses that geometric factor with all axis signs suppressed.
The comparison checks both signed sums before truncation. It is a
pilot for the sum identity, not an audit of the stored rate table.

| Alphabet | Original geometric CPU s | Moments CPU s |
|---|---:|---:|
| Second, three starts settings | 4.42176 | 0.053111 |
| Middle | 6.53469 | 0.076963 |
| Last | 6.60172 | 0.075674 |

These isolated GMP samples include neither tariff generation nor Lean
overhead. Both sides already share the two axes. Do not apply that
ratio to Lean checking time. Test family 4 at degrees 0,14,28 first,
including memory, before relying on the change.

## Timing sensitivity

Use only the last two pooled families at 1043.39+810.54 elapsed s in
LateDirectRateCache. Under the same two-pass conversion as the 6000
proxy, let f be the fraction of those two families attributable to the
geometric arithmetic. Suppose the replacement retains one quarter of
that cost and charge another 100 CPU s for proof and extra traversal.
At f=1/2, the saving is 2·1853.93·0.5·0.75−100 = 1290.4475 CPU s.
At f=1/4 it is 595.22375. At f=0 it costs 100. Both f and the retention
rate require measurement. Keep the other three families uncredited.
Reserve 12000 B for recurrence, 18000 B for identities and 5000 B for
integration, in addition to T5's 12000 B. No T5 time credit. Deduct
the saving once only against the 6000 direct proxy.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.GM | 3 | astra-w17 | LateMoments2752 pooled Horner after T5, high uncertainty | 0 | +35000 | −1290.4475 |
