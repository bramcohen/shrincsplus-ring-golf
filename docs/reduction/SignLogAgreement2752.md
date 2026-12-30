# Comparing the physical and normalized exits at 2,752

## Approach

Keep the physical HT2, HT1 and HT0 stopped executions in sequence.
Compare the remaining owner executions at the pack status test, at
the owner log entry, or at rejection. For the pack test a nonzero
status on each side suffices. There is no requirement to identify
the two output buffers.

## Estimate

At 0x74ac the taken status branch reaches 0x74b4. Two register writes
lead to the ECALL at 0x74bc. Charge three steps to the stopped run
and one additional step to issue. The zero branch jumps at 0x74b0
to 0x136c, costing two steps. At 0x8ce8 and 0x136c the stop is
immediate. On these paths the stopped registers still matter for
the full comparison. A successful-issue implication alone would
not require them.

## Proof

For a fixed oracle, record a prefix of length n by requiring that
every residual fuel gives the same final state as the residual run
and increases its step count by n. An ordinary instruction requires
a non-stopping source and a defined next state. A HASH instruction
requires its actual mode, valid arguments and the fixed oracle
answer. Compose prefixes by reassociating the fuel and step sums.
This representation excludes silently passing an earlier stop.

Apply the prefix to the remaining fuel at the interpreter limit.
At a stop or a pending halt the residual step count vanishes.
The successful pack writes zero to x10 and one to x5 regardless of
the incoming values. A rejected pack preserves x5 and zero x10.
A log entry compares the incoming values directly. Equal PCs give
equal fetches. Add only the physical prefix lengths to the three
tree step counts and reserve the pending instruction. The normalized
side needs room only in its own stopped run.
