# Reuse the same two Terminal arrival tables at every width and date

After [TerminalTwo](TerminalTwo2752.md), all nontrivial factors have
coefficients that are multiples of d = den u b / 4096. No spare
remains. Take out the power d^n at total arrival n. Then the
denominator multiplier den^(q−n) combines with d^n to give exactly
d^q · 4096^(q−n). Thus the arrival table depends only on the number
of slots q−k and on the choice. Even q disappears from its indices
when stored as a triangle. The thinning rates still depend on u,b.

## Polynomial statement

In Paired.Duty.RefinedGate at 8311a0c66,

```lean
abbrev Factors := List (ℕ × ℕ)

def weighted (q d : ℕ) : Factors → Polynomial ℕ
  | [] => 1
  | f :: fs => twoRates q (f.1*d) (f.2*d) * weighted q d fs

def triangle : Factors → ℕ → ℕ → ℕ
  | [], e, l => if e+l = 0 then 1 else 0
  | f :: fs, e, l => triangle fs e l +
      (if e = 0 then 0 else f.1 * triangle fs (e-1) l) +
      (if l = 0 then 0 else f.2 * triangle fs e (l-1))

theorem weighted_coeff (q d : ℕ) (fs : Factors) (fit : fs.length ≤ q)
    (e l : ℕ) (he : e ≤ q) :
    (weighted q d fs).coeff (e+(q+1)*l) = d^(e+l) * triangle fs e l
```

First show triangle vanishes when fs.length < e+l by induction on
fs, splitting the zero-index tests. Prove weighted_coeff by induction
on fs generalizing e,l. The base uses that e+(q+1)l vanishes iff
e+l vanishes. Write P for the tail. The coefficient of the head
product is the coefficient of P plus two shifted coefficients
multiplied by the head weights. The shift q+1 contributes zero at
l=0 since e ≤ q. At positive l it reads (e,l−1). The shift 1 at
positive e reads (e−1,l). At e=l=0 it is zero. **At e=0 and l>0
it reads (q,l−1)** by arithmetic on the exponent. This is zero by
the induction hypothesis and the support lemma since the tail has
strictly fewer than q factors. This boundary is the reason for fit.
Now each nonzero shifted term gains one power d, completing the
induction. This proof also handles d=0 with 0^0=1.

## Instantiation at a peak window

Define lists of unscaled factors as follows.

```lean
def badges (a b c : ℕ × ℕ) : ℕ → Factors
  | 0 => []
  | 1 => [c]
  | j+2 => List.replicate j a ++ [b,c]

def peakFactors (n y : ℕ) : Factors :=
  badges (0,2) (0,4) (8,8) y ++ badges (2,2) (4,2) (8,2) (n-y)

theorem peak_weighted (u b q k y : ℕ) :
    arrivalPoly (peakWindow q k y) u b q =
      weighted q (den u b / 4096) (peakFactors (q-k) y)
```

Prove that weighted sends append to multiplication and replicate to
a power by induction. Apply arrival_peak. For each palette use
age_zero, age_one or age_many and unfold rateUnit, enter and ageRate.
These give the displayed lists directly. Their lengths are y and
n−y, so fit holds when y ≤ q−k. The two rows at n ≥ 2 share the
factor list consisting of the first (8,8) and the last n−2 Z factors.

## Line identity

At e ≤ n ≤ q, applying arrivalRead and weighted_coeff gives
incomingWord at lane q n e equal to d^n times the triangle entry
(e,n−e). With den = 4096*d use mul_pow and pow_add to deduce
the claimed factor d^q · 4096^(q−n). Pull d^q outside the sum by
distributivity. The maximum of the two products commutes with
multiplication by this nonnegative factor. There is no rounding,
no division of the continuation, and zero added μG.
