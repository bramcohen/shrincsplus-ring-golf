# Compute both pooled input flags from one sequence

Use the common radix from [LateBuckets](LateBuckets2752.md).
Fix u,b,R,x,y,z,w. All formulas below are for output false. Apply
the two-accumulator rule of [LateMoments](LateMoments2752.md) as before.

Write P and Q for Sums.sumOffers at false and true respectively,
and Eⱼ for Sums.fee at index j with its own false offer and
reservation true. Let e,f,g be E₁,E₂,E₃ masked respectively by
x,y,z being at most cap b, using zero on a failed test. E₀ stays
unmasked. Let σ be the product of the four false axis signs.
Set

    U = 4*(e+f+g)
    V = 2*(e*f+e*g+f*g)
    W = e*f*g
    D d j = Sums.remaining d P j
    F d = 8*P^d + V*D d 4 - (U*D d 2 + W*D d 6)

Interpret the last subtraction in ℤ. With these names in scope
the two target equalities in the Sums namespace are

    fastTariff u b d R false false x y z w =
      σ * 2 * (F d + 8 * ((P : ℤ)^d + 2*(Q : ℤ)^d))
    fastTariff u b d R true false x y z w =
      σ * E₀ * (d : ℤ) * ((d-1 : ℕ) : ℤ) * F (d-2)

For the proof factor each false axis sign from both choices of
its reservation. For x this gives 2 and −e. Within the cap this
uses (−1)(−e)=e, outside it uses e=0. Likewise for y,z. Thus the
coefficients of selections of size 0,1,2,3 are 8,−U,V,−W by
expanding (2−eX)(2−fX)(2−gX). The w sign multiplies the initial
fee, which is 2 or E₀. An initial zero exits with zero on both sides.

For false input the size-zero value uses payZ false, hence
2(P^d+Q^d) in place of P^d. The correction is P^d+2Q^d.
For true input all selections use the ordinary power with two
additional reserved seats. For every j,

    D d (j+2) = d * (d-1) * D (d-2) j.

At d=0,1 both sides vanish. Otherwise peel two factors from the
falling factorial. The exponents agree by associativity of truncated
subtraction in the form d−(j+2)=(d−2)−j. This also covers j>d−2.
The two claimed equalities follow by distribution.

For the recursive definition of PairLite.fall, induct on j for
fall d (j+2)=d*(d−1)*fall (d−2) j. The base unfolds twice and
the step multiplies by d−(j+2). The zero branch of remaining
agrees with the unconditional product even for 0^0.

## Implementation bound

Advance d in order within a point. At the start of step d keep
P^r for max(0,d−6) through d, Q^d, and the last two available
pairs for F. Each pair (a,b) denotes a−b, so store the two sums
of nonnegative products separately. Add the correction only to
the positive lane for the false input.
Multiply the pair two steps back by E₀*d*(d−1) for true input,
using zero before step 2. Apply σ by swapping lanes if negative.
Advance both powers by one multiplication each, drop expired
history and store the new uncorrected pair. This proves the state
invariant by induction without computing an Int difference inside
the point loop. Subtract only after the appropriately signed
contributions have been combined. Do not truncate an individual
pair or a partial sum.

For either large alphabet an independent expansion at every d
would request 29+27+25+23 ordinary P powers and 29 Q powers for
false, and 27+25+23+21 P powers for true. This counts feasible
indices even when their prefactors vanish. The recurrence uses
56 advances per point. Power requests and advances need different
timing weights. A streamed run accumulates both flags across
degrees before flushing each center, so it also needs the full
triangular moment state. Test peak memory with this order. Shard
degrees if needed, seeding the few previous powers and two F values
at each shard boundary.

## Check and census

Run python3 -I -B docs/reduction/scripts/LatePaired2752.py.
Stdout SHA256 962b0fe5177eb2d5c766d91bcd2f36aecf84a9c0c99c8bd5acd9df04a4eb3657.
All 456634 point comparisons passed against the eight-mask driver
at the BG widths. These comparisons share the offer inputs. The
pilot keeps full history, evaluating the indicated differences
as integers. It checks the algebra rather than Lean resource use.

Use the remaining non-geometric half of the GM model for families
4 and 5. If 20 percent is eligible tariff work and half of that
is saved, credit 1853.93·0.2·0.5 s. Charge 80 s for state handling
and proof checks. With no reuse the delta would be +80 s. Reserve
12000 B for the identities and 16000 B for the state and fold.
Do not combine with K3 or K3R tariff credit.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.PF | 2 | astra-w17 | LatePaired2752 after BG with fixed radix | 0 | +28000 | −105.393 |
