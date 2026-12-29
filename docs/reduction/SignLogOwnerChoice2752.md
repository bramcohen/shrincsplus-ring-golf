# Owner choice with separate terminal facts

## Approach

Choose the physical endpoint according to the selected owner's outcome.
A success ends at the accepting halt. A retry ends at the owner handler
with the lower frame and stack pointer intact. This avoids an equality
of terminal registers between a model failure and a physical failure.

## Estimate

The owner prefix cap counts through arrival at the endpoint. Include the
preceding reveal and call when lifting from the ring entry. Charge one
further instruction to execute the halt on success. The retry reserve is
accounted separately.

## Proof

Concatenate the preceding prefix with the owner prefix. On success, use
the endpoint identity and the issued predicate to establish a successful
exit. On failure, the miss address is already a stop. Apply the stopped
owner miss theorem after composing the lower frames.
