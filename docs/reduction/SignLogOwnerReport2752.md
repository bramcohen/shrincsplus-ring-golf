# Owner report after the final reveal

## Approach

The physical run starts at the final tree stop. The owner report starts
at the ring entry reached after the reveal and advance. Its model side
uses the selected target at that entry.

## Estimate

Add the HT0 reveal and advance length once. Only the physical owner
prefix counts against its cap. Finishing a prefix at an endpoint needs
no further instruction in the stopped interpreter.

## Proof

Open the final ready predicate to recover the ring entry, the initial
prefix and its lower frame. Compose that prefix with the supplied owner
prefix. Use the endpoint identity to recover the exact state and count
of the stopped run. On a model failure, compose the lower frames and
retain the endpoint stack and failure address.
