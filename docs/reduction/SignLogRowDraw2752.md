# Judge coordinates inside a logged row

## Approach

For each physical stage and place use the canonical header of the
judge input. Vary its four-word payload and inject the resulting
queries into the stage region excluding key words.

## Estimate

There are exactly 2^256 available payloads. The table must contain
all such one-block queries. The complement of their image provides
the coordinates used to construct the offer order.

## Proof

Read the four payload words at offsets two through five to show
injectivity. Decode the header by the four coordinate projections.
The tag classifier identifies the desired address and excludes a
key word. Split the region into the complement and the embedded
payloads. The refreshed prefix reads the installed answer at each
of these coordinates because a judge word is not a message.
