import Uniform2754IncompleteTop32Data
import Uniform2754IncompleteWordRound32
import Uniform2754IncompleteMaskB32P3G0
import Uniform2754IncompleteMaskB32P3G1
/-!
The stored rows of the cut-32 step of the Incomplete suffix, penalty group 0 (older-name counts
0 to 5, penalty 3) at load 28, kernel-checked (judeallred-f1, CH40b).

Thirty declarations `top_k`, one per center count, each `decide +kernel` on
`IncompleteTopEval.topChk`: the kernel recomputes the exact rows from the mask tables of the
group, the rounded word table and the packed return rows, and compares them digit by digit with
the stored rows `IncompleteTop32Data.TP`.
-/
namespace Uniform2754.IncompleteTop32G0

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteTopEval

top_rows top IncompleteMaskB32P3G0.MT IncompleteMaskB32P3G1.MT IncompleteWordRound32.Wr
  (List.getD IncompleteTop32Data.PA 0 []) (List.getD IncompleteTop32Data.WS 0 [])
  (List.getD IncompleteTop32Data.TP 0 [])

#print axioms top_all

end Uniform2754.IncompleteTop32G0
