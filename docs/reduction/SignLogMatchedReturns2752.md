# Selected return witnesses

## Approach

Give one successful return for each model run and check the heap only
at the addresses on the selected model path. On failure give the physical
and representative zero returns.

## Estimate

The physical budget is the request prefix plus the existing descent
allowance. Both normalized prefixes carry their own fuel obligations.

## Proof

For each possible physical witness, reverse the selected path comparison
using descent uniqueness. This provides the universal cell equality
required by the return theorem. The failed case is unchanged.
