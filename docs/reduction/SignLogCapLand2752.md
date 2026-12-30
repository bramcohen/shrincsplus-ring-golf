# Reaching the stopped success PC

## Approach

An ordered lower search returns a selected report. Read its actual
children and follow the existing dispatch and reveal proof up to the
first success PC. Retain the original stopped interpreter throughout.

## Estimate

Allow ten million steps before the request. The reveal costs at most
684 times nine plus 682. Adding the largest builder and search allowance
still leaves over fifty billion instructions in the stopped interpreter.

## Proof

Use the selected report to construct the lower inputs at the actual
result state. Concatenate the caller prefix, request prefix and selected
dispatch. TreePath.result identifies the stopped endpoint at the full
fuel limit. Contraposition then gives list exhaustion at a failed stop.
The caller supplies a prepared request and an ordered heap.

## Lean

SignLogCapLand2752 supplies the success and failure implications.
The script checks the allowance at both supported path depths.
