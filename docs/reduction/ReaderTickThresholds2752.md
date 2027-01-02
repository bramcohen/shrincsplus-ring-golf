# Matching service ticks by fee thresholds

## Approach

A row can use any tick paying at least its own action fee. These sets of
eligible ticks are nested. Apply finite Hall to this family, checking only
the cuts at fees actually available to action rows.

## Estimate

Measured from the type of TickMatch in ReaderInstalledTaggedSuffix2752.
Both sides use Fin (Q − 2 − 4). The row map takes values in Fin 14, so
at most 14 comparisons of counts suffice for each ticket, even when the
suffix is empty. Repeated fees give repeated comparisons. There is no
rounding or slack.

## Worked argument

Write c(r) for the fee of action row r, a(i) for the row at position i
and b(j) for the fee of tick j. For each row r require

    |{i : c(r) ≤ c(a(i))}| ≤ |{j : c(r) ≤ b(j)}|.

A paying permutation injects the left set into the right set by
transitivity. Conversely consider any nonempty set S of positions. Pick
i in S minimizing c(a(i)). Every position in S contributes to the left
count at row a(i). Every tick on the right is eligible for i and hence
belongs to the union of the eligible sets of S. The displayed bound
gives Hall's inequality. For empty S it follows from nonnegativity.
Hall supplies an injection of the finite index type into itself, hence
a permutation. This argument uses only a linear order on the fees.

Specialize a to the installed row function evaluated at the natural
suffix index, c to the action fee and b to the fee of the tick at the
shifted suffix index on the same cleaned core. This is precisely TickMatch.
The threshold bounds for actual tickets remain a gap.
