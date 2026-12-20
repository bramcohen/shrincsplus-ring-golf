import Uniform2754IncompleteTop32Data
import Uniform2754IncompleteWordRound32
import Uniform2754IncompleteMaskB32P8G0
import Uniform2754IncompleteMaskB32P8G1
/-!
The stored rows of the cut-32 step of the Incomplete suffix, penalty group 1 (older-name counts
6 to 12, penalty 8) at load 28, kernel-checked (judeallred-f1, CH40b).

Thirty declarations `top_k`, one per center count, each `decide +kernel` on
`IncompleteTopEval.topChk`: the kernel recomputes the exact rows from the mask tables of the
group, the rounded word table and the packed return rows, and compares them digit by digit with
the stored rows `IncompleteTop32Data.TP`.
-/
namespace Uniform2754.IncompleteTop32G1

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteTopEval

top_rows top IncompleteMaskB32P8G0.MT IncompleteMaskB32P8G1.MT IncompleteWordRound32.Wr
  (List.getD IncompleteTop32Data.PA 1 []) (List.getD IncompleteTop32Data.WS 1 [])
  (List.getD IncompleteTop32Data.TP 1 [])

#print axioms top_all

end Uniform2754.IncompleteTop32G1
