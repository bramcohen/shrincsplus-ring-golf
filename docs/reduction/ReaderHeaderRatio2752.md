# W19.61 Exact price ceilings with a checked reciprocal table

At 315d20a4c in Alias29.Header.Price keep the first two branches of
price unchanged. In the last branch write

    X = (B q u b t)^n · 2^200
    y = 40n + s/256
    r = s % 256
    N = R^r, D = lo^r, Y = 2^y.

The answer is divUp (X·N) (Y·D) since R = 2^40. When r = 0
use divUp X Y. Otherwise set P = 2^208 and extract K from field
r−1 of a generated natural with 255 little-endian 208-bit fields.
Check in the kernel for each r from 1 through 255 that

    K·D ≤ P·N < (K+1)·D.

Generation uses floor(P·N/D), which fits because lo > R and r > 0.
The proof needs just the checked inequalities on the extracted fields.

Compute A = X·K and z = (A + 2^(208+y) − 1) >>> (208+y).
If A+X ≤ z <<< (208+y), return z. Otherwise evaluate the original
division. Keep the large powers inside the fallback branch. The
generic lemma for the accepted case is

    theorem ratioExact (X Y N D P K : ℕ) (hy : 0 < Y)
        (hd : 0 < D) (hp : 0 < P)
        (hl : K*D ≤ P*N) (hu : P*N < (K+1)*D)
        (ok : X*K + X ≤ divUp (X*K) (P*Y) * (P*Y)) :
        divUp (X*K) (P*Y) = divUp (X*N) (Y*D)

Indeed z is divUp (X·K) (P·Y) by shift division. Write w for
the original ceiling. Using the ceiling comparison from W19.60,

    X·K·D ≤ X·P·N ≤ P·w·Y·D.

Cancel D to get z ≤ w. Conversely,

    P·X·N ≤ (X·K+X)·D ≤ z·P·Y·D.

Cancel P to get w ≤ z. The non-strict first inequality handles
X = 0. The fallback needs no error estimate. For instance X=1,
Y=1, N=D=1 and K=P make the test fail despite the correct lower
ceiling, which is why the test is sufficient only.

Retain the original definition as priceSlow and prove
price q u h e t = priceSlow q u h e t by the branch split above.
Use this equality before unfolding priceSlow in Alias29HeaderExp
at the local eq proof. The ticket checks evaluate the fast definition.

Run python3 -I -B docs/reduction/scripts/ReaderHeaderRatio2752.py.
All 3087 final-branch prices agree with the direct integer evaluation.
There are 17 zero residues. For 192, 200 and 208 bits respectively,
493, 55 and zero of the other 3070 prices need fallback. SHA256 of
the 208-bit bank's lowercase Python hex representation is
29e921ee6b549fac94014b9cc3a5a707617ab140eb38d451d07c0620020c7969.
The example table is generated, with no literal bank charged.
Reserve +8500 B for generation, checks, the comparison proof and
integration. Model 0 μG and zero CPU credit until the paired run
includes generation, the 255 checks, kernel cost, peak memory and
printed axioms. This targets the final price division, independently
of W19.60's exponential ceiling and W19.59's ticket source encoding.
