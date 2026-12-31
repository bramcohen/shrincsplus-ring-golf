# Scan to the capped history test at 2,752

## Approach

Use the existing log image's salt, parsing, target and coordinate
windows. Separate the x26 comparison from every earlier instruction.
The statement needs the moving scan state, including its history.

## Estimate

The one-block salt uses 12 ordinary cycles. Parsing and routing take
89 plus at most two ticks. The jump and coordinate and history tests
cost at most 315 together. A restored skip adds seven, giving 425.

## Proof

The salt call uses the header, x8, x9 and x25. Its answer determines
the four reply words at the fixed destination. Pass these words to
the coordinate check, keeping the indices and marks in the register
frame. Match the row and pair test and the log lookup with the same
history. At the end a match has either advanced to the shared restore
or supplied the paid entry arguments. No step here uses a constant
limit for x26.
