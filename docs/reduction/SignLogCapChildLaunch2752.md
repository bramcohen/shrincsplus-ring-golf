# From startup to the normalized owner seek at 2,752

## Approach and expected result

Specialize the pointwise result of SignLogCapChildNormalized2752.md
at the actual launch state. The boot frame already contains the
count table, memory frame and startup evidence. Thus a successful
top pair and a successful pick for its mark should suffice under
BootPaths. This removes the separate boot table and Primed hypotheses.
The result concerns a single run, with no assumption that launch
can be recomputed using the owner's restricted hash.

## Proof

Fix a hash h and a pair P returned by the full top scan. Apply
BootPaths to h and P. Use BootFrame.front with its time, calls and
span assumptions and the same pair equation. The resulting Started
identifies the evaluation of launch at h with that of startup at h
by launch_eq.

For the decoder table, startup_eq_first identifies startup with the
first scan state of the boot frame. The frame time bound 4416150000
is within CYCLE_LIMIT. The first projection of the counts field is
the width-54 table. Apply Table.preserve and first_mem on each cell,
whose address is at least 0x28200 and therefore at least 4160.

Use owner_startup on the same frame, time and span. Apply
OwnerStartup.primed at the salt and finite target with the digest pick
for the mark of P. Rewrite the table and Primed conclusions to launch
using the equality above. Discard the one-step prefix for h. The
prefix is constructed afresh by normalizedOwner for the chosen owner
hash, starting from exactly this launch state.

In particular take the owner hash to be ownerHash p h. If the target
read from the reference row equals the finite carry, unfolding
ownerState and substituting this equality gives exactly the required
origin. The chosen seek and installation witness still precede the
choice of unique tips and old widths. Good, absence of overflow,
Choices and RingFields are required for the resulting Prepared
conclusion. This step supplies neither a uniform root nor a proof
that the reference row returns an in-range target.
