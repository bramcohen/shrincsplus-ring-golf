# Costs of prefixing a tracked path (R.5.4.3.3.7)

The terminal bit changes the suffix k from 4 to 84845. It has no
other effect on the arithmetic. For each side use a common bound

    i + L ≤ M → m + k ≤ L → i + m + k ≤ M.

Associate the left-hand side to i + (m + k), add i to the second
inequality and use transitivity. When weakening without a prefix,
compose the two inequalities directly. When increasing the rank from
M to B, add the unchanged 40 times the slot count, then the same
credit on the right of both sides. These are exact natural-number
identities and require no case split on the amount of credit.

In a single-file experiment without project dependencies the two
branches and two sides were isolated with exactly those suffixes.
Three runs of each proof, ordered A B B A A B, gave median reported
type-checking times 20.5 ms using four omega calls and 0.381 ms with
the common lemma, including the lemma. Median elaboration times were
27.7 and 6.38 ms. The direct isolated proof has no axioms. These are
measurements of the arithmetic only. The project modules still need
their bundled VM build.
