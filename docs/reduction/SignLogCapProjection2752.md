# The lower stage flag on a variable answer table

## Approach

The stage runs startup with the common query filter. It then runs its
tree with the corresponding address filter. Read the acceptance flag
of the base run directly, without reconstructing the selected leaf
value from its replay.

## Estimate

The projected hash is a total function. An allowed query receives its
original answer and all other queries receive zero. Evaluating only the
Boolean flag requires one base run and no bound on the number of replay
queries. The upper digits distinguish 412, 512, and 992 possibilities
at the three successive lower stages.

## Proof

Apply the evaluation theorem for restrict to the segment, retaining
the startup state produced on the outside hash. Project selectLeaf onto
the shared flag, then use Record.value. The lower two calls take their
target from the earlier stages evaluated on the reference hash. Thus a
local failure is precisely a failed machine stop on the projected hash.

## Lean

SignLogCapProjection2752 proves flag and lower_miss. The script checks
that zeroing the unselected lower digits preserves each header.
