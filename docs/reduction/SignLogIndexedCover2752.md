# Indexed failure cover at 2,752

## Approach

Fix a hash, the successful root pair and its mark. Follow the physical
driver only when its semantic run issues. Retain the exact list of
failures in each scan state. An existential history would lose the
connection to the next selection. Use the same hash and visit program
on every edge.

## Estimate

Write N = 2^25, K = 15 and D = 2^21. Allow 4,416,150,000 interpreter
steps to the first scan, 471 per scan and 2,839,000,000 per payment.
The two independent maxima cost 62,805,287,472 steps, below the
67,017,582,400 cycle plan. This bound concerns interpreter fuel only.
The cycle argument still uses the sloping limit.

## Proof

Start the scan with i = j = 0 and the empty list. The final 33 steps
of the first resume deliver that exact history. At an active cut,
j < K and i + D j < N. The scan consumes salt index i. A direct miss
increments x25 and tests the limit. A history miss restores the
registers before the same test. Both preserve the exact list.
The selected edge keeps the paying state and the same place. The
12 preparatory steps, one hash, at most 61 routing steps, jump, at
most 314 history steps and seven restoration steps fit the scan bound.

On a paid issue require a successful exit including HALT. On the first
failure retain its stage f. Write the log with the current list, then
follow the slot test and resume with list (p,f)::fs. The write takes
at most 13 steps and the remaining path at most 37. Only require
a link to a further scan for active successors. The successful semantic
path excludes all other successors.

Induct on N−i. Reserve 471 (N−i) + 2839000000 (K−j) steps. Each skip
uses one scan allowance. Each failed payment consumes one scan and
one payment allowance. On issue those same two allowances suffice.
Compose with the initial link and use the output failure equivalence
to contradict a missing signature. The interpreter step links are
needed in addition to cycle bounds because closed segments can fail.
