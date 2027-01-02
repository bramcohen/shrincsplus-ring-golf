# RP-2. Exact tick decreases under tag refinement

Use the same grid in the coarse and refined certificates
and express each page value in its own grid ticks. Convert
the exact affine coefficients to those units. For a fixed
refined representative r, write its affine row as
`c_r + Σ_t A_rt x_t`, with every coefficient nonnegative.
The integer row value is its ceiling.

Let U be the coarse least page valuation extended to all
original states through its top maps. For its refined
representative r, let `q_r` be the inherited coarse tick.
Define the inherited row slack

```
sigma_r = q_r − c_r − Σ_t A_rt U_(b+1)(t).
```

This slack is nonnegative. The coarse least next page is
ordered in the tags at fixed counts. Applying the exact
advance preserves that order. The refined representative
is below the coarse representative for the same state.
Thus its ceiling on the coarse next page is at most the
coarse tick, which also bounds its unrounded affine value.
For a supplied nonminimal certificate the same proof needs
the order of the coarse next page, or a direct slack check.

Suppose the refined next page has tick decreases `delta_t`
from U. The exact refined tick decrease at r is

```
delta_r = floor(sigma_r + Σ_t A_rt delta_t).
```

Indeed the new affine row is `q_r − S` with
`S = sigma_r + Σ_t A_rt delta_t`. Since `q_r` is an integer,
`ceil(q_r − S) = q_r − floor(S)`. The new affine row is
nonnegative, so this subtraction gives a valid natural tick.
With nonnegative integer decreases bounded by the old ticks,
the equation also admits the standard exact integer form.
Write the old affine value on r as `B_r / D_r` for a
positive `D_r`, and its coefficients as `a_rt / D_r`. Then

```
delta_r = (D_r*q_r − B_r + Σ_t a_rt*delta_t) / D_r
```

with natural division. The decrement of an original state
is the decrement of its refined representative because the
coarse representative of each refined group is constant.

If r is unchanged and all successors with positive
coefficients have zero decrease, the least coarse tick has
slack in `[0,1)` and the tick stays unchanged. More generally
even a changed successor may leave the tick unchanged
until the slack plus the weighted decrease reaches one.
The support of changes thus lies in the backward closure
of the split groups under positive dependencies. At
unchanged exact roots, multiply the decreases by the
installed root weights to obtain the decrease in the
original numerator after restoring the root tick size.

This gives an incremental way to screen proposed splits
when the old rows and slacks are available. A standalone
certificate can rerun the original refined row checks and
needs no slack data. Caching coarse and refined quantities
inside a kernel check needs separate size and memory
accounting. No such saving is assumed here.
