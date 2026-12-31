# Seed retention at 2,752

## Approach

Track exactly the two seed addresses 16 and 24 separately from the upper
tables. Include them in the extra route words relative to the live state and
in the finite retry frame. This leaves the generic retry word list intact.

## Estimate

Both addresses lie below 4096. Neither is a refusal store or a decode or HT3
scratch word. Each transition should preserve both with no added steps.

## Proof

Use the reply frame and attached decoder memory equality to identify each
decoded word with its live value. A request reads these same fields.
A successful handoff preserves both via the route frame. On refusal the
retry frame transports them from the HT3 output to the failure site.
Exclude both from the bitmap and log write region and apply the low arm
of the resume memory equality. Thus the two entry equalities are available
again for the next live scan.
