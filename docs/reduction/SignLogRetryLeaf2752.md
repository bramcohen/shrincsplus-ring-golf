# Instruction allowance for the physical lower leaf builds

## Approach

Keep the instruction count of the actual leaf trace, including
one instruction for each single-block hash. Use the ordinary cycle
bound only for non-hash instructions.

## Estimate

If the cycle bound is C and there are B blocks, the instruction
allowance is C minus 129 times B. This holds for each of the
three lower layers and does not require evaluating their sums.

## Proof

Every ordinary instruction costs at least one cycle. Induct over
the trace, adding one instruction at each hash instead of its
130 charged cycles. The trace execution theorem preserves the
exit for every remaining fuel. Combine it with the leaf frame
and the cycle and block bounds of the physical build.
