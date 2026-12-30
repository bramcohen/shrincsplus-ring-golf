# Ordinary cycles per lower offer

## Approach

Separate the single hash from the two straight-line setup windows.
For the suffix, recover ordinary instructions from its empty trace.
Use the exact cost of the first thirteen restored instructions and
the maximum cost of four for each remaining instruction.

## Estimate

The setup costs 22 + 17 ordinary cycles. A draw miss costs at most
73, a draw hit at most 12179. The return costs at most
13 + 4(25 − 13) = 61. This gives 173 ordinary on a miss and 12279 on
a hit. Both fit 206 plus an additional 65536 for a hit. An empty
budget or immediate miss uses at most five instructions and no hash.

## Proof

Take the stopped interpreter at exactly the prefix length. If all
the steps were consumed and the query list is empty, neither a stop
nor an invalid step can be the first transition. An executed hash
would put its query first. The only remaining case is an ordinary
step, so induction recovers the execution and its cycle count. Given
a known ordinary prefix, deterministic fetch and execution identify
the remaining suffix, including the additive cycle equation. This
justifies charging the common register restore once.
