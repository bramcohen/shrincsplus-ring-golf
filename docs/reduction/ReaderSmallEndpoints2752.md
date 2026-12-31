# Certify the maximum selection cost at an endpoint

W19.30 concerns dates 1 through 10 at 315d20a4c. Keep date
zero separate. This test can precede the original selection
checker directly. Only the proof of cell_limb and commutation
in ReaderSmallDiagonal2752 is needed, with no scalar sweeps.

## One comparison per adjacent pair

Use A=mix 4 1 and Q=mix p q as in ReaderSmallDiagonal2752.
For the reversed raw word x of length N+1 put f(i) equal to
its digit N−i for i≤N. Assume q positive and 111p ≤ 400q.
The left endpoint condition is

    (400q−111p) f(i+1) ≤ 11q f(i)   for every i<N.

The right endpoint condition reverses these inequalities.
Choose the left in case of ties. For a failed guard or a
mixed row keep the original check.

A transcription target in Uniform2754.Small.Packed is

```lean
theorem left_step (p q N w : ℕ) (f : ℕ → ℕ)
    (hp : 111*p ≤ 400*q) (hw : w < N)
    (h : ∀ i < N, (400*q-111*p)*f (i+1) ≤ 11*q*f i) :
    100*q*cell p q f (N-(w+1)) (w+1) ≤
      111*cell p q f (N-w) w
```

Use the reversed hypothesis and conclusion for right_step.
Indeed the hypothesis is exactly 100q Af ≤ 111 Qf at those
indices by expanding and cancelling. Each mix is monotone
and commutes with natural scaling. Applying a mix to a
pointwise inequality on a prefix of length r+1 preserves it
on the prefix of length r, by the inequalities at i and i+1.
Apply w copies of A and N−w−1 copies of Q. The prefix still
contains index zero. Commute A and Q as in W19.26 and evaluate
there to obtain the claimed result.

Write C_w for cell p q f (N−w) w. The actual threshold before
rounding is C_w 100^w / (q^(N−w) 111^w). Its denominator is
positive. Cross multiplication of two consecutive thresholds
and cancellation gives exactly 100q C_{w+1} ≤ 111 C_w for
the left case. The right case gives the reverse. Taking
ceilings preserves order. Thus testing just the indicated
endpoint suffices, including N=0. The generated maximum is
also unchanged. To recover the original check keep all limb
bounds, all growth guards and the endpoint comparison, use
cell_limb at every w and apply the monotone chain to propagate
that comparison. There is no hypothesis on how the raw row
was generated.

## Packed implementation

The adjacent test may be scalar or use a single word comparison
with guard bits. Assume f(i) ≤ M=2^256, x < B^(N+1), B=2^600,
and q ≤ 2016 (the largest SmallV denominator is 32·63).
Set H=B/2 and

    G = H (B^N−1)/(B−1)
    L = 11q floor(x/B)
    U = (400q−111p) (x mod B^N).

L and U contain the products on f(i) and f(i+1) in corresponding
fields from high to low. Each product is strictly below H
since 400·2016·M < H. Hence each digit of G+L−U is in
[1,B−1], and its high bit is set exactly when the corresponding
digit in L is at least that in U. This follows also by summing
the per-digit equalities against powers of B and cancelling U.
The condition for the left endpoint is therefore
((G+L−U) AND G)=G. Exchange L and U for the right endpoint.
At N=0 the zero mask gives the vacuous test. For an unbounded
word first reduce it modulo B^(N+1), which leaves all observed
limbs unchanged.

## Pilot and cost

Run scripts/ReaderSmallDiagonal2752.py. It compares each mask
with the scalar tests, checks monotonicity of the entire list
of rounded thresholds whenever a test passes, and verifies
the endpoint maximum. Excluding date zero:

| Outcome | Rows | Selection expressions avoided |
|---|---:|---:|
| Left | 6663 | 54494 |
| Right after left fails | 78 | 202 |
| Mixed | 1071 | 0 |

This saves 54696 out of 80892 selection expressions on one
traversal. A left-only implementation saves almost as many.
Count the mixed rows alone for any additional W19.26 or W19.27
selection strategy. The method does not remove the dot
computation or the field and growth checks. Allow +15000 B
including common scalar lemmas and the guard implementation,
0 μG and zero CPU credit before a queued measurement. Prefer
the scalar guard first if proving the packed form costs more
than its measured benefit.
