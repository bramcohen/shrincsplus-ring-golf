import Uniform2754IncompleteWordRound
import Uniform2754IncompleteWords32
import Mathlib.Tactic.Eval
/-!
The word table of the cut-32 law of the Incomplete suffix, rounded up to multiples of `2^-112`,
kernel-checked (judeallred-f1, CH40b).

`Wr` holds, by good flag, `k`, `n`, mask and survivor count `i ≤ k + n`, a numerator over `2^112`
that is at least the entry of the word table of `spec32` (`IncompleteWords32.W` over `den`), and
below `2^118`.  Sixty kernel declarations `wr_g_k` check it entry by entry (`wrChk`).

`Wr` is computed by `eval%` (`IncompleteWordRound.wrGenAll`, which recomputes the word table).  It
is used only through the kernel-checked declarations `wr_g_k`.
-/
namespace Uniform2754.IncompleteWordRound32

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteLaw IncompleteWordCert IncompleteWordRows IncompleteWordRound

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
noncomputable def Wr : List (List (List (List (List ℕ)))) :=
  eval% wrGenAll spec32 (2 ^ 560) 112
    (combineAll (allBlocksA spec32 (2 ^ 560) 29 rows32 158) (allBlocksB spec32 (2 ^ 560) 29 rows32 158))

word_round wr spec32 (2 ^ 560) 112 118 IncompleteWords32.W Wr

#print axioms wr_all

end Uniform2754.IncompleteWordRound32
