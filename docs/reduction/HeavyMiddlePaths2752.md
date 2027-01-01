# RetainedContact §9 on paths of block labels

Fix an endpoint e and one front branch throughout. Use the rates for e
even below the preceding endpoint. A block label records the incoming
and outgoing count and flag, the number of arrivals and enough data
to determine its exit test. For blocks 9 and 10 put its test value at
zero. For earlier blocks put it at the adjusted exit count C+m−h,
with the two-unit saturated deduction in the first block of width 16.
Set entries that disagree with the label's indices to zero. This lets
us use one finite label type and a test independent of matrix indices.
In particular a label with m=0 has zero compulsory-arrival price. There
is no subtraction of an arrival from m in a free turn.

For a sequence f of labels let M(f) be the maximum of these tests
and let T(f) be the product of the block actions on the final pair
(g,0), in chronological order from the left. An action is

    B(g,h) = (Xg, Xh + Yg).

Use the forward initial pair (v, normal·v) and evaluate by pairing
the first coordinate against the second and vice versa. Equivalently
add normal·X to Y at the first eligible block and set the initial
second vector to zero. Before this block Y is zero. The off-diagonal
entry in a product of two such actions is X₁Y₂+Y₁X₂, so there is
exactly one front charge, even if every Y vanishes and only normal
contributes.

For a cap t, sum T(f) over M(f)≤t. This equals the backward fold of
the matrices obtained by summing each block's entries over labels
with test ≤t. The empty word contributes the terminal pair since
its maximum is zero. Split a nonempty word into its first label and
tail. Its test succeeds exactly when the two tests succeed. Distribute
the finite sum over the two components of the first action, interchange
the label and state sums, and apply the induction hypothesis to the
tail. Pairing the result with the initial vectors commutes with the
same finite sum.

At e=1 take this expression unchanged. Otherwise subtract it at the
preceding endpoint a, using the same unrounded terms in both folds.
By MiddleBand.bracket_sum this retains exactly a<M(f)≤e. Any path
price enlargement is justified on this restricted sum before rounding.
With nonnegative entries, each step is monotone in both coordinates.
Thus rounding the guard and each backward step up to multiples of
2⁻²⁰⁰ at e gives an upper bound, and rounding down at a gives a lower
bound. Subtract in this order. The result is an upper bound for the
one bracket, with no independence assumption on the label tests.
The physical cover, the entries and the numerical comparisons are
separate obligations.
