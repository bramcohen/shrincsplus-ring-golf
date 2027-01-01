# Row bounds for public walks (R.5.4.3.3.7)

For natural j and n, the common facts are

    1 < j → 1 ≤ j
    j < n → j < 2*n
    4 ≤ j → 1 < j
    4 ≤ j → j < n → 1 ≤ j/2 ∧ j/2 < n.

The first follows by weakening. For the second, use n ≤ n+n = 2*n.
For the third, compose 1 < 4 with the hypothesis. For the fourth,
2 ≤ j implies 1 ≤ j/2 and j/2 ≤ j gives the strict bound.

Use the first bound for both agreement and the row scan. In the
child case, j = 2 or j = 3 gives 1 < j directly and j ≤ 3 < n.
The matched and child cases can therefore share a lower bound for
the installed headers and their residue, and use the doubled upper
bound for limits, frame ends and twins. The parent divisor in the
deep matched case uses the fourth fact. No row data or memory
observations enter these inequalities.
