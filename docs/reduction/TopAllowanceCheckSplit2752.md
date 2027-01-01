# Check the root allowance in bounded blocks

This is the direct recurrence case of the endpoint invariant in
[NonceTimeRoot2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/532cb5907/docs/reduction/NonceTimeRoot2752.md).
The table data at 339386afd and 752b4c1cab have the same SHA256
`bfbc938a05abafc235dbbd6ff0cc99cdd4a9da49761ce9e748cc9e659b930d30`.
Keep the original rowBill evaluation in each step. The optional
minimum-line optimization is outside this experiment.

Define a scan of n increments from (i, r, w) that returns the
final factor and bill (s, z) and the sum A. For zero increments
return (r, w, 0). Otherwise compute r' and w' by the original up
and rowBill, recurse from (i+1, r', w'), and add the first term
(w'−w) × tail i. The paper invariant is

    increments L R (n+k) i r w =
      A + increments L R k (i+n) s z.

In the zero case the two increments agree and A is zero. In the
successor case peel the same first increment on both sides.
The induction hypothesis with index i+1 and state (r', w') gives
the remaining equality. Addition associativity and
(i+1)+n = i+(n+1) align the right side. No monotonicity assumption
is required, since both computations use the same natural
subtraction.

Use fourteen blocks of length 512 and a final block of length
15 for the 7,183 increments. A Python generator computes literal
input and output states and a subtotal for each block from the
original data. Lean verifies each block with the unchanged
rowBill, up and tail. The assembly applies the invariant to
compose those exact endpoints, using k = 0 at the last block.
It computes row zero once and compares the resulting integer
with the original bound, proving the exact existing statement

    root_checked : rootFits (sheet west) (sheet east).

Each block is a separate worker, so its computed state is a
small certificate with three natural numbers. The total number
of recurrence steps stays fixed. File launches and proof
composition add overhead, and the split gives a memory gain
only if those processes have smaller Linux peaks.

Reproduce the literals with `python3 -I -B generators/ht3_allowance_root.py`.
The output root total agrees with the earlier 68-segment reference
calculation. The Lean-source digest is
`7d3ee6f4ddc6d044837eb082382a198da683250132f80e7f953789f154b5c39c`,
taking TopAllowanceCheck, TopAllowanceRootChunk, and chunks 00 to 14
in order, each preceded by its module name and a line feed.
