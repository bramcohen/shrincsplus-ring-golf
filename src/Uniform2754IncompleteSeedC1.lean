import Uniform2754IncompleteSeedData
/-!
Kernel checks of the seed tables, part 1 of 5 (judeallred-f1, CH40b): the law, the thresholds and the atoms.
-/
namespace Uniform2754.IncompleteSeedC1

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteLaw

theorem law_ok : law = LW := by decide +kernel

kernel_family cdfc 81 (fun c => cdfChunk LW c = List.getD CT c [])

kernel_family atm 16 (fun m => atoms (ctAt CT) LW m = List.getD AT m [])

#print axioms law_ok
#print axioms cdfc_all
#print axioms atm_all

end Uniform2754.IncompleteSeedC1
