# Keep the shared instruction facts on the timed path

At 2be852bc6 the installed verifier constructs exact Steps from
the instruction lemmas of DivideRun and ExtractRun. Move those
lemmas with their definitions and namespaces to DivideFacts and
ExtractFacts. Import DivideFacts in ExtractFacts. Restore the
original imports via the two Run modules for clients of the general
statements. In particular the following pair uses the same prEnd.

```lean
-- Alias29.U2752.DivideRun
theorem prologue_run (hc : CodeAt im s.pc prologueCode)
    (valid : accessValid (s.getReg .x12) 8 = true) : ∃ c, Steps im s 4 c (prEnd s)
-- Alias29.U2752.Verifier.FirstDivide
theorem prologueAt {p : Word} (site : CodeAt image p prologueCode)
    (pc : s.pc = p) (valid : accessValid (s.getReg .x12) 8 = true) :
    Steps image s 4 4 (prEnd s)
```

With im = image and p = s.pc the latter implies the former with
witness four. For arbitrary im the existing proof instead uses
the four supplied fetches and chains four transitions. Preserve it
as well as trim_run and extract_run on the general path.

The verifier uses the ten-step extraction prefix. On a zero offset
its branch jumps to the exit. Otherwise eight more steps assemble
the two shifted words using the extra load under its validity
assumption. The register and memory equations at these intermediate
states are shared, as are the taken and fall-through program counters.
Keep the local simplification set in both extraction files and keep
all irreducibility attributes with their definitions. No step counts
are inferred from an existential time.

Redirect VerifierDivideLoop, VerifierExtractSteps and
VerifierExtractWindow. Retain CombineTail on the original general
path. Charge the complete new Facts sources and import differences
against 9,655 and 17,708 program bytes only if both general modules
are absent from the final roots. Recheck both paths.
