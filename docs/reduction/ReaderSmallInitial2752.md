# Date zero needs only one raw entry per SmallV row

W19.29 covers b=0 in the three initial checks at every load
1 through 28 at 315d20a4c. This cut works on the original
rowCheck directly. There is no need to implement triangles
or packed sweeps to take it.

## Statements for transcription

Inside Uniform2754.Small.Packed use

```lean
theorem rowCheck_initial (N q T : ℕ) (f : ℕ → ℕ)
    (hn : N ≤ 28) (hq : 1 ≤ q) (hu : q ≤ 63)
    (hz : ∀ i, 0 < i → i ≤ N → f i = 0) :
    rowCheck N 0 q T f = true ↔ f 0 ≤ M0 ∧ f 0 ≤ T

theorem test_initial (n u : ℕ) (v : Bank) (hn : n ≤ 28)
    (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    test Series.low n v u 0 = true ↔
      ∀ k ≤ n,
        let r := raw (hist Series.low u 0) (denominator u 0) (v u 1) k 0
        r ≤ M0 ∧ r ≤ v u 0 k
```

## Proof

Write R=2^600, M=2^256 and r=f(0). By totalNeq and hz the
reversed word equals r R^N. Only j=N can contribute, since
j<N gives 0<N−j≤N. The row's first field test gives r<R in
the forward direction. In the reverse direction r≤M suffices.
Consequently the word's limb at N is r, and every limb below
N is zero. The w=N field comparison gives r≤M in the forward
direction. This includes N=0.

For w≤N the growth check holds since

    5^w q^(N−w) M ≤ 64^N M ≤ 2^424 < R.

Now the selected limb is exactly

    limb R ((1+4R)^w (q^(N−w) (r R^N))) N = q^(N−w) r.

Cancel R^N in the division. Modulo R the first factor is one
and q^(N−w) r is below R by the bound just proved. The last
comparison at w=0 therefore gives r≤T by cancellation of
positive q^N. Conversely, if r≤T, multiply by q^(N−w) and
use 100^w ≤ 111^w to obtain every comparison. This proves
rowCheck_initial in both directions.

At date zero skip is 4, shape is 0, hits is zero, and both
mixed coefficients are zero. Thus for m>0 and k+m>8 the
wide polynomial is zero since its second factor is 0^m.
For k+m≤8 the only new finite fact needed is

```lean
theorem first_shape_short (k : ℕ) (hk : k ≤ 8) :
    Series.data 0 k < 2^(192*9)
```

Split the nine cases and check their closed values. In the
tagged source k=0 is zero and each other word uses k+1
digits of width 192. Hence for m>0 the shift by 192(9m+i)
leaves zero for every i. The dot of the zero sequence vanishes.
Its rounded value is zero by positivity of the denominator,
since (0+D−1)/D=0 for D positive. This gives hz. Substitute
num=0 and den=u−1, unfold block, and apply rowCheck_initial
for each k≤n. This gives test_initial.

## Implementation and price

Generate t at date zero directly from r for each k. Keep
the packing width at 256 bits and compare the **read back**
value to r in the new checker. In particular do not assume
that r≤2^256 implies the strict packing bound. If r=2^256
the comparison to the decoded value cannot pass. For each
u check the resulting scalar inequalities by List.all and
the original checks for dates 1 through 4. Combine these by
cases on the date to recover checks n v u 0 5 and use the
original Series.split and verified declarations.

Run scripts/ReaderSmallDiagonal2752.py. All 84 initial calls
gave the stated zero masses for m>0, the closed form for each
of 13482 selected limbs and the exact same 1302 targets r,
each strictly below 2^256. This removes 12180 raw evaluations
containing 188790 dot summands, and all 13482 packed selection
expressions at this date. These are counts for one traversal.
The digest of all generated words is unchanged.

Allow +9000 B for proofs, one shared splitter and modified
generation and checks. Price at 0 μG and zero CPU credit until
measured. The cut removes one of the seven equal-sized sets
of calls, with no claim of a one-seventh time saving. If also
using W19.25 through W19.28, remove date zero from their counts
first. Only 504 of the original 588 calls remain.
