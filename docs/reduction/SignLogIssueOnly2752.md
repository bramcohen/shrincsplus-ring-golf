# Issue from a successful owner only

## Approach

Separate the actual success implication from the retry implications.
Require successful physical execution at the owner only when its selected
model result is present. This avoids comparing the exit registers on an
owner retry.

## Estimate

Sum the three physical tree caps and the owner's success allowance. The
latter includes the final halt. No steps from a model run are charged.

## Proof

A successful staged outcome supplies the three success flags and the
owner result. Transfer each tree flag to the next ready state and its
bound. Apply the owner implication at the resulting target, then prepend
the three physical tree links in execution order.
