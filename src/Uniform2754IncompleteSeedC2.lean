import Uniform2754IncompleteSeedData
/-!
Kernel checks of the seed tables, part 2 of 5 (judeallred-f1, CH40b): the survivor polynomials.
-/
namespace Uniform2754.IncompleteSeedC2

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteLaw

kernel_family2 pk 30 (fun k h => pChk AT PT k h = true)

#print axioms pk_all

end Uniform2754.IncompleteSeedC2
