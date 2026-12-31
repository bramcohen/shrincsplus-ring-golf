# CPU ranking outside Product and Uniform2754Load

Use ResourceLedger2752 and ResourceHistory2752.py at e4d24fb1c.
For H I summed user plus system by group on the pinned cpu file
(digest 55cb93656c1da4ede18c5d3bc039ee1c13e96880a67b749ae2ffd717813da7f5).
For C use successful logs in P-20261230T032701-primary-capsplit3
with olean and no error line, last timing triple, ledger order.
For D use 20261230T173545-primary-w16consol for the 81 Verifier
names as in NonceVerifierTime. The numbers rank measured samples,
with neither an extrapolation to untimed files nor a sum of jobs.

| H group | Files | User | System | CPU |
|---|---:|---:|---:|---:|
| 5.1 | 42 | 2850.39 | 115.90 | 2966.29 |
| 8.3 | 86 | 497.97 | 1486.86 | 1984.83 |
| 7.2 | 186 | 742.75 | 1223.47 | 1966.22 |
| 4.1 | 179 | 1080.72 | 868.25 | 1948.97 |
| 5.2 | 41 | 601.61 | 284.10 | 885.71 |
| 7.1 | 53 | 250.56 | 319.57 | 570.13 |
| 3.1.1 | 20 | 71.58 | 119.81 | 191.39 |
| 7.3 | 9 | 32.52 | 49.82 | 82.34 |
| 8.2 | 6 | 20.75 | 53.43 | 74.18 |
| 9.5 | 5 | 20.25 | 42.95 | 63.20 |
| 8.1 | 3 | 12.42 | 28.73 | 41.15 |
| 4.2 | 3 | 12.52 | 26.33 | 38.85 |
| 6.3 | 1 | 6.81 | 25.17 | 31.98 |
| 9.2 | 2 | 8.10 | 16.15 | 24.25 |

Replace 1940.61 of G8.3 by D's 317.92 + 480.44, obtaining
842.58 s before any other changes. The existing G8.3 batch,
import and closed-form proposals consume the same observations.

| C family | Files | CPU | CPU intersecting S by name |
|---|---:|---:|---:|
| Chain | 157 | 6758.21 | 29.59 |
| Reader or Coupled | 19 | 194.23 | 0 |
| FinalP or Columns | 10 | 104.44 | 93.50 |
| residual | 8 | 79.85 | 0 |
| Transport or Outside | 1 | 9.42 | 9.42 |

In particular there is no additional credit for deleting the old
ChainBinsB4 enumeration. The wider source-matched sample at ce555759e
has 382 Chain observations at 4852.79 s, of which 2229.53 user.
After the 5.76 s startup allowance the residual is 2652.47 s.
Keep H5 separate from the replacement G5 model until their actual
consumers are identified. Source equality alone cannot establish
that a historical job and the final program have identical imports.

## A single coefficient for each checked plane slot

Work at cae8a714ff with Alias29FastCDF, Alias29QuickDiff,
Alias29CDF and Uniform2754ChainBinsPlane. This is a paper
replacement for the weight argument in checkedSlot at id only.
It leaves the four component evaluations and Dense.agrees unchanged.

Let c = Paths.cap b ≤ 8, t = Paths.tuple4 x y z w and tᵢ ≤ c+1.
Let M consist of the coordinates equal to c+1. Write dᵢ = c on
M and tᵢ elsewhere. Use R = 2^24 and idx from Alias29.CDF. Set

    A(M) = ∏ i ∈ M, axis (17^i.val)
    H = Paths.hist (Paths.lookup b) (Paths.radix b)
    v = ((H * A(M)) >>> (24 * idx d)) % R.

The exact replacement theorem in the Paths namespace, with
Alias29.CDF open and using a computational product of four
conditional factors for A, is

~~~lean
theorem slotWeight (b x y z w : ℕ)
    (ht : ∀ i, tuple4 x y z w i ≤ cap b + 1) :
    quickDiff b id x y z w =
      let t := tuple4 x y z w
      let M := Finset.univ.filter fun i => t i = cap b + 1
      let d : Quad := fun i => min (t i) (cap b)
      let A := ∏ i ∈ M, axis (17^i.val)
      (-1 : ℤ) ^ (4 - M.card) *
        ↑(((hist (lookup b) (radix b) * A) >>> (24 * idx d)) % R)
~~~

For the left side apply quickEq and Transform.evalSweep after casting
to rationals. At every in-range corner exactCount counts letters
a whose four digits are strictly below that corner. Include the
coordinate upper tests in the product of the four indicators to
give zero on all other corners. Exchange the finite letter and
corner sums and apply Fintype.prod_sum backwards. Each coordinate
contributes

    [digit < tᵢ] − [tᵢ+1 ≤ c+1] [digit < tᵢ+1].

This is 1 on M by boundedness and minus the equality indicator
elsewhere. Thus the sum is the claimed sign times the number of
letters agreeing with t off M. The cast is injective.

For the right side use exactHist. Expand the product as in shifts_eq,
using the singleton zero offset at coordinates outside M. Equivalently
use all CDF.Shift with weight one exactly when every off-M shift
vanishes, and weight zero otherwise. Multiplying adds exponents.
All digits plus shifts are at most 16. Their indices are below
83521. Total weight is bounded by 2048 × 6561 < R, so Radix.recover
and CDF.atPower extract the exact coefficient without carries.
Use Nat.shiftRight_eq_div_pow to identify the extraction. By CDF.inject
the contributing shifts must add to d coordinatewise. Each matching
letter has exactly one such shift, c minus its digit on M and zero
off M. Nonmatching letters have none. This proves the identity,
including the cases of zero digits and four wildcard coordinates.

For execution specialize once to each of the sixteen masks and
reuse the resulting closed Nat terms. Begin with M empty, where
the product is one, and retain quickDiff on every other mask until
the cost of the multiplications is known. An alternative is one
lookup per mask into a precomputed product with its equality
proved once. Keep the old extraction order for the packed slots.

## Trade sensitivity

The six ChainBinsPlane0 through Plane5 source matches in the W22
sample total 245.39 CPU s including 180.94 user. The redirected
imports of the data files need fresh measurements. The ranges are
9,8,8,8,10,9. There are 35410 slots and 449238 in-range corner
occurrences counted before any caching, by summing L^4 and
(2L−1)^4. The interior-only pilot covers 21956 slots. If 30 percent
of user CPU scales with in-range corner visits and extra declarations
and mask products cost 10 seconds, the full replacement saves about
40 seconds. Kernel caching can invalidate that model. No measured
saving is claimed. A large bit shift repeated per slot is a risk.
Compare the same lines in Plane4 before and after, with axiom prints,
peak RSS and replay. No reduction of startup time is charged.

| Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---:|---:|---:|---|
| spend | 0 | −40 | +8000 | high |

The source figure allows a generic coefficient proof and the four
factor specialization. Count only in the wider Chain inventory and
only if the six checks are retained.
