# Proof cost of the first stopped scan

## Approach

Apply the [initial resume calculation](SignLogCapBoot2752.md) to
the joint stop at boot or scan. Keep the boot and scan comparison
parametric in fuel. Compare a run with the stronger stop to each
run with one stop removed only when the retained stop holds at
the joint endpoint.

## Estimate

The five boot windows have lengths 4, 5, 17, 6, 1. Their sum is
33. A lower request has four ordinary instructions, as calculated
in [the request note](SignLogHeadRequest2752.md). A fixed ordinary
block has an empty query trace and consumes its length in fuel.
No proof step needs a concrete expansion of the initial fuel.

## Proof

Before the joint endpoint neither individual stop fires. Induction
on the remaining fuel therefore follows the same fetched instruction
in the two interpreters. An ordinary step prepends no query. A hash
step prepends its actual query, since mapping the answer does not
change the calls. At the joint endpoint the retained stop gives
immediate agreement. Concatenation adds lengths and appends traces
by associativity. To continue from boot to scan, subtract the consumed
fuel and reserve 33 steps. The five slices exclude the scan stop and
their last state satisfies it. Hence the extra trace is empty.

The comparison is conditional on boot being the first joint stop.
There is no conclusion here about which stop occurs on arbitrary input.

## Lean cost

Use one parametric comparison and separate trace lemmas for single
instructions. Reuse the existing symbolic blocks. Check the few code
windows by direct lookup, with only two request addresses. Keep the
signer payload comparison independent of the instruction array by
using the generic initial-state equality. Do not normalize an entire
signer image, enumerate the fuel, or replay a search in the kernel.
