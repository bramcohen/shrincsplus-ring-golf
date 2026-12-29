# Fixed-hash HT3 batch for the 2,752 signer

## Approach

Use the matched code windows for the installed signer. Follow the
dispatch and loop of HT3FinalState2752 and HT3FinalWalk2752. Record
an actual endpoint and fixed segment at each recursive call. This
avoids having to recover an intermediate state from the continuation
in a variable-length simulation.

## Estimate

Keep the legacy step limit and actual compression count separately.
A pair call uses 13 preparation instructions and a one-block hash,
for 14 steps and 143 cycles. Its reply uses 18 more cycles than
steps. Therefore each completed pair contributes 17 ordinary cycles
in addition to its step count after subtracting 130 per block.
This is a parametric estimate. It does not establish the startup
allowance.

## Proof

At a filter return use its ordinary execution directly. Prepending
ordinary steps adds their full cycle price. At a query, choose the
reply of the fixed hash, prepend the hash and preparation steps,
and add one block. The price equation records the exact residual
at the endpoint. Use the original cursor induction, frame facts
and history constructors with this interpretation. The resulting
batch preserves the original output list, cost evidence and history.
