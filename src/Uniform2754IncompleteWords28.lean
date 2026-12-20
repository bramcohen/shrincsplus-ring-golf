import Uniform2754IncompleteWordRows
/-!
The word table of the cut-28 law of the Incomplete suffix at capacity 29, kernel-checked
(judeallred-f1, CH40b).

All entries `W[good][mask][k][n][i]` with `k + n ≤ 29` of the word table of `spec28`, through
`IncompleteWordCert.cert`: 54 blocks at `x = 2^540`, each in two halves of the word list (the first
188 words and the rest), one kernel declaration per half, then the combined tables.  `words28` is
the statement about `IncompleteWord.table`; the block of the cut reads its word table through it.

The lists `VA`, `VB`, `W` are computed by `eval%`.  They are used only as right-hand sides of the
kernel-checked equations of this file (`blk_a_j`, `blk_b_j`, `W_ok`) and through `words28`.
-/
namespace Uniform2754.IncompleteWords28

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open Finset IncompleteWord IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordCert
  IncompleteWordRows

set_option maxRecDepth 10000000 in
noncomputable def VA : List (List (List ℕ)) := eval% (allBlocksA spec28 (2 ^ 540) 29 rows28 188)
set_option maxRecDepth 10000000 in
noncomputable def VB : List (List (List ℕ)) := eval% (allBlocksB spec28 (2 ^ 540) 29 rows28 188)
word_blocks blk spec28 (2 ^ 540) 29 rows28 188 VA VB

set_option maxRecDepth 10000000 in
noncomputable def W : List (List (List ℕ)) :=
  eval% (combineAll (allBlocksA spec28 (2 ^ 540) 29 rows28 188) (allBlocksB spec28 (2 ^ 540) 29 rows28 188))
set_option maxRecDepth 100000 in
theorem W_ok : combineAll VA VB = W := by decide +kernel

/-- **The word table of the cut-28 law.**  Every entry with `k + n ≤ 29` is the kernel-checked
numerator `wnum W` over `den`. -/
theorem words28 (good : Bool) (M k n i : ℕ) (hM : M < 16) (h : k + n ≤ 29) :
    table (range spec28.count) spec28.comp spec28.fee good M k n i
      = (wnum W (2 ^ 540) good M k n i : ℚ≥0) / den spec28 k n :=
  cert spec28 (by decide) (2 ^ 32) (2 ^ 540) 29 (by decide) rows28 rows28_ok 188 VA VB W blk_all W_ok
    good M k n i hM h

#print axioms words28

end Uniform2754.IncompleteWords28
