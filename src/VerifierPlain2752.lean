import VerifierPlainGroup
import VerifierPlainFields
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {s : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {p : Pair}
theorem total (valid : (layer l.val).Valid v.word) :
  let k := (layer l.val).plain
  calls l v k + ∑ j : Fin 9, v.word (Fin.natAdd k j) = newV l.val := by
 have sum := valid.2
 rw [Fin.sum_univ_add] at sum
 have eq (i : Fin (layer l.val).plain) : digit l v i.val = v.word (i.castAdd 9) := by
  rw [digit,dif_pos i.isLt]
 dsimp only [calls]
 rw [← Fin.sum_univ_eq_sum_range]
 simp only [eq]
 exact sum
#print axioms total
end Alias29.U2752.Verifier.Plain
