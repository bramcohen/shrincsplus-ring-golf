import Uniform2754IncompleteWordRows
/-!
The word table of the cut-32 law of the Incomplete suffix at capacity 29, kernel-checked
(judeallred-f1, CH40b).

All entries `W[good][mask][k][n][i]` with `k + n ≤ 29` of the word table of `spec32`, through
`IncompleteWordCert.cert`: 54 blocks at `x = 2^560`, each in two halves of the word list (the first
158 words and the rest), one kernel declaration per half, then the combined tables.  `words32` is
the statement about `IncompleteWord.table`; the block of the cut reads its word table through it.

The lists `VA`, `VB`, `W` are computed by `eval%`.  They are used only as right-hand sides of the
kernel-checked equations of this file (`blk_a_j`, `blk_b_j`, `W_ok`) and through `words32`.
-/
namespace Uniform2754.IncompleteWords32

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open Finset IncompleteWord IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordCert
  IncompleteWordRows

set_option maxRecDepth 10000000 in
noncomputable def VA : List (List (List ℕ)) := eval% (allBlocksA spec32 (2 ^ 560) 29 rows32 158)
set_option maxRecDepth 10000000 in
noncomputable def VB : List (List (List ℕ)) := eval% (allBlocksB spec32 (2 ^ 560) 29 rows32 158)
word_blocks blk spec32 (2 ^ 560) 29 rows32 158 VA VB

set_option maxRecDepth 10000000 in
noncomputable def W : List (List (List ℕ)) :=
  eval% (combineAll (allBlocksA spec32 (2 ^ 560) 29 rows32 158) (allBlocksB spec32 (2 ^ 560) 29 rows32 158))
set_option maxRecDepth 100000 in
theorem W_ok : combineAll VA VB = W := by decide +kernel

/-- **The word table of the cut-32 law.**  Every entry with `k + n ≤ 29` is the kernel-checked
numerator `wnum W` over `den`. -/
theorem words32 (good : Bool) (M k n i : ℕ) (hM : M < 16) (h : k + n ≤ 29) :
    table (range spec32.count) spec32.comp spec32.fee good M k n i
      = (wnum W (2 ^ 560) good M k n i : ℚ≥0) / den spec32 k n :=
  cert spec32 (by decide) (2 ^ 32) (2 ^ 560) 29 (by decide) rows32 rows32_ok 158 VA VB W blk_all W_ok
    good M k n i hM h

#print axioms words32

end Uniform2754.IncompleteWords32
