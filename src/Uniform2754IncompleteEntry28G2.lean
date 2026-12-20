import Uniform2754IncompleteEntry28Data
import Uniform2754IncompleteWordSum28
import Uniform2754IncompleteMaskB28P15G0
import Uniform2754IncompleteMaskB28P15G1
/-!
The stored rows of the collapsed cut-28 block of the Incomplete suffix, penalty group 2 (older-name
counts 13 to 29, penalty 15) at load 28, kernel-checked (judeallred-f1, CH40b).

Thirty declarations `top_x`, one per slice of the stored cut-32 vector, each `decide +kernel` on
`IncompleteTopEval.topChk` at zero centers: the kernel recomputes the exact row from the mask
tables of the group, the summed and rounded word table and the packed return rows of the slice, and
compares it digit by digit with the stored row `IncompleteEntry28Data.TP5`.
-/
namespace Uniform2754.IncompleteEntry28G2

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteTopEval IncompleteEntryEval

entry_rows top 2 IncompleteMaskB28P15G0.MT IncompleteMaskB28P15G1.MT IncompleteWordSum28.Ws
  IncompleteEntry28Data.PA5 (List.getD IncompleteTop32Data.WS 2 []) IncompleteEntry28Data.TP5

#print axioms top_all

end Uniform2754.IncompleteEntry28G2
