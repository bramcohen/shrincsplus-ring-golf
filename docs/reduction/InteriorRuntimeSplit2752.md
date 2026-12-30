# Import boundary for the 2,752-byte band evaluator

## Approach

Keep all definitions used for computation on a light import
path. Import the transport proof and the definitions together
only at the equality proofs. The existing module names must
continue to expose their previous declarations. Earlier
files are on branch bramcohen/w9-forward-time.

## Estimate before Lean

The complete single-file proof scratch consumed about
5937744 KiB before the closed test. Adding the first-band
equality led to a peak of 7134992 KiB. A computation using
the same definitions without heavy proof dependencies
peaked at 1831024 KiB. Aim below 2500000 KiB for the
lightweight test. The proof path must still import all the
transport theorems and may use more memory.

## Math for the proof

The packed guard calculation depends on the literal colG
and the two functions joint and late. Move all three together.
The guard input at site 44, block 11 begins with donor lag 9
and continues with lags 10 through 19. Write that list directly
using the lag conditional, the zero vector and take. Early
cost, joint maximum and the six delayed terms are then
definitionally the expression reuse v 44 11 f true. Prove the
identity by reflexivity and rewrite before applying reuse_eq.
No incoming theorem or large imported table proof is needed
to define the guard. The ordinary computation depends on
perFT and perF but never perF_eq. All remaining changes are
imports and placement of existing definitions. The public
proof module imports both the runtime and its correctness
lemmas. A test of the pure computation can now use the
runtime alone.

## Checks

The light RatesN path has 33 local modules above five cached
imports (Price, Rates, Transport and the two transport checks).
The guarded one-file test including the first band used 1697584
KiB, with 4.51 s for the equality. Use InteriorSlotState2752.py
with --quick for RatesN or without it for RatesRuntime. Neither
needs the transport proof. The proof-side tests of perF_eq,
guard44_eq, finishF_eq and ratesF_eq retained standard axioms.
In a combined scratch the additional imports simplified an
all test to a quantified proposition in fourRun. That proof
now uses only the list append equalities and the supplied
Booleans. The final light test includes this correction.

The change moves definitions out of existing modules. It is
an alternative import layout for the later build, separate
from the submitted forward stack. Existing consumers can
continue importing RatesF to get the full proof.
