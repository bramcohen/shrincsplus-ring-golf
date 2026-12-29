# Zero status in the stopped interpreter

## Approach

Follow the caller dispatch with a stop predicate that is false on the
four instruction addresses used before the failure handler.

## Estimate

The caller executes the load of four, skips the reject jump, tests zero,
and jumps to the handler. The length is four for each of the six callers.

## Proof

The first branch sees zero and four, so its target is the caller plus
twelve. The second sees two zero values and falls through. Convert the
one-step ordinary jump to a stopped prefix and append it. All four steps
preserve the stack pointer and memory. Check the four addresses for each
lower tree and the three owner rows against their respective stops.
