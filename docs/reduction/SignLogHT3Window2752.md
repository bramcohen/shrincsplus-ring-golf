# Containing the HT3 builder

## Approach

Use the same return-link argument as `SignLogLeafWindow2752` and
`SignLogLeafSteps2752`, specialized to the HT3 code. The builder can
be run with the link set to zero. Such a run cannot fetch another
instruction after returning. Relate it step by step to the legacy
builder at the actual link. Then apply the HT3 image transport.

## Estimate

`scripts/SignLogHT3Window2752.py` checks all 262 instructions.
The body [0x5e04,0x6164) has two calls to 0x6164 through x31
and one return through x1 at 0x6160. The helper [0x6164,0x621c)
returns through x31 at 0x6200 or 0x6218. Both hash sites lead back
into the body. No other instruction reads or changes x1.

## Proof

Maintain x1 = 0 and one of three cases. The PC is zero, in the
body, or in the helper with a saved x31 return address in the body.
Check both successors of each branch and every direct jump on
the decoded words. In the helper the saved link is preserved up to
its return. All data operations commute with changing x1. An ECALL
uses the same input and writes the same reply for either link.

An unfinished execution with positive fuel must start with a valid
fetch. It can therefore never be in the zero-PC case at a strict
prefix. The two possible continuing steps are ordinary execution
and a valid hash request. In each case the invariant and the
relation to the run with its link restored hold at the next state.
Induct on remaining fuel. Apply the result to `LeafAll.tree`
with the link set to zero, using its exact 31,165,283-step prefix
at zero residual fuel to show that it ends unfinished. This gives
containment for the real link without imposing any constraint on
the PC immediately after the return.
