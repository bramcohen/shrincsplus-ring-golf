# Composition with readable exits at 2752

## Approach

Use a fixed entry state across every continuation.

## Estimate of the truth

The bounds are unchanged because no additional machine instruction runs.

## Math for the proof

A pure prefix adds its length. A batch transforms the bank from j to j−1 and adds its exact block and step counts. A matched reply adds one block and at most 14 + 7i + 37 steps. Each continuation supplies the evidence at the final state.
