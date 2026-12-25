import Alias29JointUnrank
import Alias29JointOne
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme
/-- **One offer** in the sign program. -/
theorem oneSpec_SG : OneSpec Sign.image Sign.PC_CODE_u_offer Sign.PC_CODE_u_hit ufP :=
  oneSpec_of fun s hpc l rk m hl hrk hm hm8 hlo hhi hdp hsp a0 a1 a2 => WDp.unrank_run wotsAt_SG s hpc l rk m hl hrk hm hm8 hlo hhi hdp hsp a0 a1 a2

end Alias29.Images.FieldTree.Sr.UO

#print axioms Alias29.Images.FieldTree.Sr.UO.oneSpec_SG

