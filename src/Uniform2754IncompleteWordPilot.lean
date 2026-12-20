import Uniform2754IncompleteWordRows
/-!
Pilot of the word-table certificate of the Incomplete suffix (judeallred-f1, CH40b).

The word table of the cut-28 law (`spec28`: 375 words) for all `k + n ≤ 7`, kernel-checked end to
end: the 54 blocks at `x = 2^160` in two halves each, and the combined tables, on the comparison
rows of `Uniform2754IncompleteWordRows`.  `pilot28` is the resulting statement about
`IncompleteWord.table`.  It takes about three minutes; the tables at the full capacity are in
`Uniform2754IncompleteWords28` and `Uniform2754IncompleteWords32`.

The lists `VA28`, `VB28`, `W28` are computed by `eval%` and used only as right-hand sides of the
kernel-checked equations of this file and through `pilot28`.
-/
namespace Uniform2754.IncompleteWordPilot

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open Finset IncompleteWord IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordCert
  IncompleteWordRows

noncomputable def VA28 : List (List (List ℕ)) := eval% (allBlocksA spec28 (2 ^ 160) 7 rows28 188)
noncomputable def VB28 : List (List (List ℕ)) := eval% (allBlocksB spec28 (2 ^ 160) 7 rows28 188)
word_blocks blk28 spec28 (2 ^ 160) 7 rows28 188 VA28 VB28

noncomputable def W28 : List (List (List ℕ)) :=
  eval% (combineAll (allBlocksA spec28 (2 ^ 160) 7 rows28 188) (allBlocksB spec28 (2 ^ 160) 7 rows28 188))
set_option maxRecDepth 100000 in
theorem W28_ok : combineAll VA28 VB28 = W28 := by decide +kernel

/-- **Pilot, cut 28.**  Every entry with `k + n ≤ 7` of the word table of the cut-28 law is the
kernel-checked numerator `wnum W28` over `den`. -/
theorem pilot28 (good : Bool) (M k n i : ℕ) (hM : M < 16) (h : k + n ≤ 7) :
    table (range spec28.count) spec28.comp spec28.fee good M k n i
      = (wnum W28 (2 ^ 160) good M k n i : ℚ≥0) / den spec28 k n :=
  cert spec28 (by decide) (2 ^ 32) (2 ^ 160) 7 (by decide) rows28 rows28_ok 188 VA28 VB28 W28 blk28_all W28_ok
    good M k n i hM h

#print axioms pilot28

end Uniform2754.IncompleteWordPilot
