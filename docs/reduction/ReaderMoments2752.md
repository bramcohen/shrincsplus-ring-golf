# Two guard histogram shortcuts with one mixed fallback

W21.91 applies before any read from a guard bank. Keep the
old builder as specification at 6263f64d0. Use exactly the
same denominator and rounding. The following interfaces are
local to Product.

~~~lean
def moment (j : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun z => z.2 * z.1 ^ j).sum

def charge (d y : ℕ) (z : ℕ × ℕ) : ℕ :=
  z.2 * (if z.1 * d ≤ 2*y then z.1*z.1*d*d else
    (z.1*d-y)*4*y)

def total (d y : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldl (fun s z => s + charge d y z) 0

theorem linearTotal (d y : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ z ∈ xs, 1 ≤ z.1) (hd : 2*y ≤ d) :
    total d y xs + 4*y*y*moment 0 xs = 4*y*d*moment 1 xs

theorem squareTotal (d y : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ z ∈ xs, z.1 ≤ 320) (hd : 320*d ≤ 2*y) :
    total d y xs = d*d*moment 2 xs

theorem fastGuardFee_eq (q k t r : ℕ) :
    fastGuardFee q k t r = computeGuardFee q k t r

theorem fastGuardLeaf_eq (q : ℕ) :
    fastGuardLeaf q = guardFeeLeaf q
~~~

First generalize the fold seed to s. The result equals s
plus the sum of mapped charges by list induction, using
associativity in the cons case. Thus both total identities
reduce by induction and distributivity to one entry (x,c).
For the first, u = xd ≥ d ≥ 2y. If u ≤ 2y then u = 2y,
so c u² + 4y²c = 4yuc. Otherwise use (u−y)+y = u since
u ≥ y, and multiply by 4yc. This proves the additive
identity without distributing truncated subtraction.
For the second u ≤ 320d ≤ 2y so the charge is c x² d².
Empty lists have all four sums zero. These proofs include
d = 0 and y = 0 wherever the respective hypotheses hold.

## Three finite certificates

Use one table keyed by (k,t) with the following tuples
(moment 0, moment 1, moment 2).

| k | t | m0 | m1 | m2 |
|---|---|---|---|---|
| 1 | 0 | 1020 | 2320 | 5640 |
| 1 | 1 | 6242400 | 141335108 | 14410121836 |
| 2 | 0 | 1040400 | 78740632 | 9281076128 |

Certify each tuple once by kernel decision on the literal
list, including the Boolean test xs.all for the two bounds.
Convert the test using List.all_eq_true. Give the table
default (0,0,0) and prove correspondence conditional on
guardHist k t = some (den,xs) by splitting the guardHist
equations. In the default case the hypothesis contradicts
none. Keep the original den independent of m0.

Define fastGuardFee by copying computeGuardFee with just
the histogram accumulator changed. Set d = thD and
y = thN * 1020. If 2y ≤ d use 4*y*d*m1 − 4*y*y*m0 by
linearTotal and cancellation. Else if 320d ≤ 2y use d*d*m2
by squareTotal. Otherwise evaluate the original fold.
Reassociate products in the definition of charge to identify
that fold. Splitting the same outer branches and substituting
the accumulator proves fastGuardFee_eq. In particular the
r = 0 and k = 0 cases stay outside the shortcut. Define
fastGuardLeaf by substituting this function at the sole call
site in guardFeeLeaf. Function extensionality and the fee
equality give fastGuardLeaf_eq. In W21.90 use fastGuardLeaf
on both sides of the two materialization checks. Rewrite
the function once under NatBank.build in the final assembly
theorem. Keep axiom reports on all proofs.

## Sizing

Run python3 -I -B docs/reduction/scripts/ReaderMoments2752.py
with ProductTimes.tsv. The pinned fee comparison covers
q from 9 to 27 and every positive r up to 48 on all three
histograms. Of 2736 calls, 1952 use linearTotal and 316 use
squareTotal. The remaining 468 visit 92040 entries versus
538080 in total previously. Accumulator digest
3f97102229aa5b0d58dbc6464b70476dbd2afa47ac015bc68b5f86f6024dbf49.

The 36 observed retained A/B proofs for these loads cost
419.09 CPU s gross and 86.87 after separately clipping
user above 3 and system above 6.40 per file. Ignore missing
files, Defs, launches and W21.90 overhead as donors.
If half the clipped cost scales with entries, gross relief
is 36.00 s approximately. Allow 16 s for the proofs and
dispatch. Sensitivity +12000 B and −20 CPU seconds, zero
μG. No kernel measurement. If the compiler expands table
proofs at every site or the extra common declarations
cost more than the relief, leave the old builder in place.
