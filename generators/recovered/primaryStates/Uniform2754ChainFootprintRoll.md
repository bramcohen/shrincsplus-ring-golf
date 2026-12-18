# Prefix transitions from one boundary

[Roll](../../../src/Uniform2754ChainFootprintRoll.lean) is a 3,705-byte prototype.
It imports Uniform2754ChainPrefixProofSparseHigherRun. The companion
[checks](../../../src/Uniform2754ChainFootprintRollTest.lean) also import
Uniform2754ChainPrefixProofSimple4U16 and Uniform2754ChainPrefixProofIndexFlow.
Only Roll is needed for reuse. Both files use the published interfaces
at `2f85f8dc1040`.

## Integration

Start with the usual partial page at boundary `b`. To move back `d` blocks,
use `Sparse.Roll.run u n N A C b v P d`. The step at index `b-(t+1)`
applies the existing raisePage, Higher.advance and pad operations to
the preceding partial page. The page is a function. Only cells demanded
by the final scalar are evaluated. Matching each argument against its
constructors gives equal requests the same expression for kernel reuse.
`remember_eq` proves this preserves the entire page, including missing
cells. The existing cuts, rounding, deck meanings and boundary prices
are unchanged.

- `Roll.run_induction` transports any invariant from the initial page
  through these exact operations.
- `Roll.checkBatched` uses the same width, load bound, deck agreements
  and initial Checks assumptions as Index.checkBatched. Omit the cache
  parameter and the final audit argument. Its output is Checks against
  the same batchedRun. `Roll.checkRun` does the same for runSheet with
  padding zero.
- In Flexible.indexDocketOK, keep the terminal checks and merge proof.
  With an existing joint page at block eight use
  `opening u n (Roll.run u n N A C 8 12 joint 8) = some amount`
  and pass the result of Roll.checkBatched into openingOK. A costly
  case can still use one indexed boundary partway through. Apply the
  same argument below that boundary. For an unpadded suffix call
  Roll.checkRun with its own starting block and depth.
- Keep the cut pages when removing intermediate prices. For the
  six-load case, d0, d1 and d2 are still inputs. The proof does not
  assume any agreement for intermediate candidate prices.

## Evidence

Both numbers are equalities to the original scalars at width 16 with
ceiling load 6. The first starts from Simple4U16.v7 and traverses seven
blocks with a constant zero cut. The second starts from Test6.v3 and
traverses three blocks with cuts2. They leave the proof of the boundary
and all terminal checks to the caller. Neither depends on any axiom.

The isolated local build used Lean 4.33.1 on Linux. I extracted the
computational definitions from the pinned sources, including the page
queries, all four relevant deck definitions and the original numerical
inputs. I checked the recurrence, induction and both sample proofs
together, then traversed their dependencies and replayed from an empty
environment. The traversal rejects Simple4U16.main and v0 through v6,
Test6.data and data2, Test6.target and Test6.v0 through v2. None was
reachable. The union had 881 declarations and took 30.447 s in the
kernel. The induction reported propext and Quot.sound.

I also tested the two application proofs with the actual Checks,
boosted, spare, raiseOK, padOK and run definitions. This smaller harness
abstracts nextSheet and Agrees and takes the type of Higher.advanceOK
as a hypothesis. Closed replay of these two conditional proofs took
0.336 s for 1,621 declarations. Both reported propext and Quot.sound.
The supplied production file uses Higher.advanceOK directly. Its full
import build and the full competition check remain separate.

| Isolated check | Wall s | Peak RSS bytes |
|---|---:|---:|
| Computational definitions | 11.0724 | 1,890,058,240 |
| Decks and boundary fixtures | 14.7202 | 1,928,060,928 |
| Roll.run_induction, Simple4U16.roll4 and Test6.roll6 | 38.4204 | 4,500,209,664 |
| Closed replay of these three roots | 43.3858 | 4,962,103,296 |
| Conditional checkBatched and checkRun | 9.6344 | 1,886,760,960 |
| Closed replay of the two applications | 15.5243 | 2,372,476,928 |
