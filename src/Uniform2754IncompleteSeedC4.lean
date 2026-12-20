import Uniform2754IncompleteSeedData
/-!
Kernel checks of the seed tables, part 4 of 5 (judeallred-f1, CH40b): the accumulated polynomials.
-/
namespace Uniform2754.IncompleteSeedC4

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteLaw

kernel_family ak 30 (fun k => aChk PY PY1 QY QY1 AYT k = true)

#print axioms ak_all

end Uniform2754.IncompleteSeedC4
