import Uniform2754IncompleteWordCert
/-!
The comparison rows of the two laws of the Incomplete suffix, kernel-checked (judeallred-f1, CH40b).

`rows28` and `rows32` are the comparison laws `cN` of the 375 words of the cut-28 law and of the 315
words of the cut-32 law, sixteen weights per word, as produced by `IncompleteWordEval.cRows` in
base `2^32`.  They are checked by chunks of 64 words, one kernel declaration per chunk
(`chk28_i`, `chk32_i`), and concatenated (`rows28_ok`, `rows32_ok`).

The lists `parts28`, `parts32`, `rows28`, `rows32` are computed by `eval%`.  They are used only as
right-hand sides of the kernel-checked equations of this file and through `rows28_ok`, `rows32_ok`.
-/
namespace Uniform2754.IncompleteWordRows

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteLaw IncompleteWordEval IncompleteWordCert

noncomputable def parts28 : List (List (List ℕ)) := eval% (allChunks spec28 (2 ^ 32) 64 6)
word_rows chk28 spec28 (2 ^ 32) 64 6 parts28
def rows28 : List (List ℕ) := eval% (cRows spec28 (2 ^ 32))
set_option maxRecDepth 100000 in
theorem flat28 : parts28.flatten = rows28 := by decide +kernel
set_option maxRecDepth 100000 in
theorem rows28_ok : cRows spec28 (2 ^ 32) = rows28 :=
  rows_cert spec28 (2 ^ 32) 64 6 parts28 rows28 (by rw [count28]; decide) (by decide +kernel) chk28_all flat28

noncomputable def parts32 : List (List (List ℕ)) := eval% (allChunks spec32 (2 ^ 32) 64 5)
word_rows chk32 spec32 (2 ^ 32) 64 5 parts32
def rows32 : List (List ℕ) := eval% (cRows spec32 (2 ^ 32))
set_option maxRecDepth 100000 in
theorem flat32 : parts32.flatten = rows32 := by decide +kernel
set_option maxRecDepth 100000 in
theorem rows32_ok : cRows spec32 (2 ^ 32) = rows32 :=
  rows_cert spec32 (2 ^ 32) 64 5 parts32 rows32 (by rw [count32]; decide) (by decide +kernel) chk32_all flat32

#print axioms rows28_ok
#print axioms rows32_ok

end Uniform2754.IncompleteWordRows
