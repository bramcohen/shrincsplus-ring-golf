# A stable name for the original 2,752-byte submission

## Approach

Define `legacy2752` from the keygen, original signer and verifier
images directly. This gives execution proofs that use `Signer.image`
a fixed submission even if the installed sign field later changes.

## Estimate

The original signer uses 7,964 instruction words and 40,960 payload
bytes, for 72,816 bytes. No instruction or payload changes here.
The sign field, keygen field, verification field and wire sizes need
four projection equalities.

## Proof

Projecting the sign field gives `Signer.image`. Projecting either
other field gives the corresponding component of `images2752` since
both submissions take those images as the same arguments. The wire
sizes are fixed by the submission constructor. These equalities use
only definitional reduction. They say nothing about equality of runs
of different sign programs.

## Elaboration cost

Use reflexivity for the four projections. No traversal of either
instruction array or new execution argument is required.
