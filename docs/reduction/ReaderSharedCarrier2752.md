# One carrier for the suffix and row 7

## Approach and estimate

Apply the carrier correction in #670 to the row 7 caller of
the suffix constructor. The estimate is one interface change.
The handoff revision for the suffix and paid observation
interfaces is 85dad852320187585d55b2503b0f4e6a31813f3f.

## Worked argument

Write P for the winner template and n for Q minus 6. The
outer index is a row, a table and an element of P.spare.
Together with the tape of length n it gives a carrier via
PopGate47.tapeEquiv P n. In hUsE apply usability to the image
of the pair of this outer index and the tape. In hcovL apply
the missed event to the image of exactly the same pair after
forgetting the usability proof. Thus both arguments match
the suffix constructor without projecting away the spare
coordinate. This is an equivalence, so each carrier has one
preimage and the exact multiplicity is unchanged.

The installed grid still needs a bound on missed weight.
This change supplies no estimate of that weight. The owner
start used for paid lookup remains jointOwnerStartAt and the
positive posterior witness remains available to the reader.
