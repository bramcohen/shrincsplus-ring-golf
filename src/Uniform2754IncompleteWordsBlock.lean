import Uniform2754IncompleteLaw
import Uniform2754IncompleteWords28
import Uniform2754IncompleteWords32
/-!
The word tables of the two suffix blocks of the Incomplete line, as kernel-checked numbers
(judeallred-f1, CH40b).

`IncompleteLaw.block28` and `block32` take their word table from the closed-form laws.  For every
name capacity and every choice of slot polynomials, each entry `word good M k n i` with `M < 16`
and `k + n ≤ 29` is the numerator `wnum W` of `Uniform2754IncompleteWords28` (`…32`) over `den`.
These are the entries the fold reads at name capacity at most 29.
-/
namespace Uniform2754.IncompleteWordsBlock

open IncompleteBlockFold IncompleteLaw IncompleteWordInt IncompleteWordCert

set_option maxRecDepth 1000000 in
theorem block28_word (cap : ℕ) (groups : List Group) (good : Bool) (M k n i : ℕ) (hM : M < 16)
    (h : k + n ≤ 29) :
    (block28 cap groups).word good M k n i
      = (wnum IncompleteWords28.W (2 ^ 540) good M k n i : ℚ≥0) / den spec28 k n :=
  IncompleteWords28.words28 good M k n i hM h

set_option maxRecDepth 1000000 in
theorem block32_word (cap : ℕ) (groups : List Group) (good : Bool) (M k n i : ℕ) (hM : M < 16)
    (h : k + n ≤ 29) :
    (block32 cap groups).word good M k n i
      = (wnum IncompleteWords32.W (2 ^ 560) good M k n i : ℚ≥0) / den spec32 k n :=
  IncompleteWords32.words32 good M k n i hM h

#print axioms block28_word
#print axioms block32_word

end Uniform2754.IncompleteWordsBlock
