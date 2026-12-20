import Uniform2754IncompleteSeedData
import Uniform2754IncompleteTop32Data
/-!
Kernel checks of the seed tables, part 5 of 5 (judeallred-f1, CH40b): the comparison with the seed table `IncompleteTop32Data.Vs`.
-/
namespace Uniform2754.IncompleteSeedC5

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteLaw

kernel_family hk 30 (fun k => hvChk AYT IncompleteTop32Data.Vs k = true)

#print axioms hk_all

end Uniform2754.IncompleteSeedC5
