# Charging discarded H3 states by continuation value

This is an alternative proof of [FinalDate](FinalDate2752.md) (1)
for the same integer replay. It avoids comparing two collections of
rounded edges. A collected layer is a list, and no assumption about
unique keys in that list is needed.

Fix the joint grid and a subset A. At time t use the sum F_t of
`centerFuture` over A, with the entire center-sensitive test still
inside each summand. The frame argument through `box_root` and
`root_bound` gives
2^256 Σ_A M ≤ value(F_0,initial). Linearity in the continuation
gives F_t = step_t F_{t+1}. Nonnegativity follows from step_nn.
At the last layer T=j+1 the compatibility bound gives F_T≤2ω,
where ω is 5 on pending states and 1 otherwise. Define B_T=2
and B_t=g_t B_{t+1} for the growth factors in FinalDate. If
step_t ω ≤ g_t ω on reachable states then backward induction
gives F_t≤B_t ω. One may restrict this inequality to states
reachable before pruning, including children of discarded keys.

Let U_t be the actual reduced integer layer before filtering, and
K_t its retained sublist. Let D_t be the weighted dropped sum.
Linearity on lists gives

    value(F_t,U_t) ≤ value(F_t,K_t) + B_t D_t.
    value(F_t,K_t) ≤ value(F_{t+1},U_{t+1}).

The second line is step_bound on each retained entry followed by
value_edges and value_collect. This only uses rounding upwards.
Any replay budget Z starting at zero with
g_t (Z_t+D_t) ≤ Z_{t+1} consequently satisfies

    value(F_0,initial) ≤ value(F_t,U_t) + B_t Z_t.

The existing ceiling and nonnegative C allowance satisfy this,
including the no-loss case. Thus 2^256 Σ_A M ≤ Σ_A Y + 2E₀
for every A, with E₀=Z_T. Take A exactly where 2^256 M > Y.
The pointwise envelope N'=max(Y,2^256 M) now satisfies all three
mass inequalities in HeavyDateReceipt, since the sum of N'−Y
is the difference over this A. N' is a rational proof witness.
Only Y and E₀ enter the numerical evaluations. This changes no
replay operand and no installed price. The previous full integer
bound still holds independently.

The same induction works with a per-date witness that the dropped
sublist has value at most B_t D_t. This separates the linear loss
argument from the population invariants for the growth estimate.

## A single finite condition

For any cut, take top(d) to be the maximum of zero and the prices
of d over the joint grid. This maximum is nonnegative and bounds
each price. It is at most the replay's possibly larger bound obtained
by maximizing off and carried charges separately, since that bound
dominates every summand's price. Apply price_loss with N' above and
multiply by the nonnegative W/2^256. Sum by min(8,d−3), apply the
natural ceiling to each of the nine groups, and sum once. Therefore
it suffices at each installed cell to exhibit a cut for which this
single natural number is at most dateCap. This condition contains
only arithmetic and finite combinatorial sums. The maximum can avoid
a separate monotonicity lemma when the entire grid is evaluated.
This does not claim that a naive kernel computation on the prefix
layers is feasible.
