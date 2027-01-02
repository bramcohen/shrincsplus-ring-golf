# Callback return observations

## Approach

Recover the smaller return observation used by the nonce comparison
from the existing proof for CallbackAt. Retain its original interface.

## Estimate

Measured by inspecting ReaderPhysicalReturn2752, the proofs of flags,
links, tipChildren, observedAt and halfAt read two fields of the callback
witness, height and done. The last three also use the owner view.

## Worked argument

Keep the caller, original state and returned state in the type of done,
including the exact answer to the original query. The frame of done
preserves the flags and selected cache links. The owner layout puts
the chosen pointer in the range covered by that frame. The snapshot
gives the terminal observation. Induct back along the path with the
preserved children to get equality at the start. Height identifies
this observation with the requested owner half. Thus these proofs
factor through the record of height and done. A CallbackAt supplies
both by projection. No peer, acceptance or execution witness follows
from the smaller record, and none is asserted.
