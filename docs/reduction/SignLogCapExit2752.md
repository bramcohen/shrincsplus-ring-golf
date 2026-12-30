# Failed caller exits at 2,752

## Approach

Use the caller status tests at the result PC. Keep the history,
counters and saved data independent of the successful handoff.

## Estimate

Zero costs four steps to reach the handler and fifty through
retry. Four costs three steps to reach reject and three to stop.
Use the common bound of fifty-four ordinary cycles and no hashes.

## Proof

The zero branch preserves all memory. Transport the row-specific
failure data and the scan invariant to the handler, then use the
failure continuation. The four branch closes without a successor.
A closed segment satisfies the same postcondition.
