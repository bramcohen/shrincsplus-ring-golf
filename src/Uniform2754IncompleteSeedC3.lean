import Uniform2754IncompleteSeedData
/-!
Kernel checks of the seed tables, part 3 of 5 (judeallred-f1, CH40b): the fee stage and the window polynomials.
-/
namespace Uniform2754.IncompleteSeedC3

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteLaw

kernel_family qk 30 (fun k => qChk PT QT k = true)

kernel_family pyk 30 (fun k => pyChk PT PY PY1 k = true)

kernel_family qyk 30 (fun i => qyChk QT QY QY1 i = true)

#print axioms qk_all
#print axioms pyk_all
#print axioms qyk_all

end Uniform2754.IncompleteSeedC3
