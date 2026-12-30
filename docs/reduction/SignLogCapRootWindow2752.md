# Connecting the six root seek windows

## Approach

Give the shared descent proof a code window at each of the three lower
and three owner seek sites. Separate code installation from the conversion
of a half-step into the register and memory hypotheses.

## Estimate

The fresh descent needs the first 18 instruction positions. Installation
also checks the 27-word join and four-word advance used by the shared
window. For both root addresses the selected and opposite child
addresses agree with the two offsets at all 24500 possible half-steps.

## Proof

Use image slices at the three locations required by the shared window.
The stop PCs are outside the first 18 positions. Rewrite field reads by
the root register, then reduce the index parity to identify the children.

## Lean

SignLogCapRootWindow2752 supplies the preconditions of the shared descent.
The execution statement must also stop before the callback or miss.
