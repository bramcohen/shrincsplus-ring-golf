# First failure on the physical sequence of stopped runs

## Approach

Use the very same HT2, HT1, HT0 and owner executions as the issue
proof. At each failure take only the prefix ending at that stage.
Compare the reached stage flags to the final PC, retained memory
and instruction total for that prefix.

## Estimate

Sum only the instructions actually executed. A stage failure
requires 45 instructions of remaining room. The theorem makes
no assumption about executions after the first failing stage.

## Proof

Each stopped execution transfers the interpreter exit for any
remaining fuel. Compose the links up to the reported failure.
Unfold the abstract stage outcome in order, using the first false
flag or missing owner value. Only the corresponding reached
comparison is invoked. This yields the failure prefix required
by the retry progress lemma.
