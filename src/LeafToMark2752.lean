import LeafChain2752
import LeafCoefficients2752
namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
def base (i : Word) := ((945 * i) <<< 4) + 0x830000
def extra (i : Word) := ((945 * i) <<< 2) + 0xe40000
shrincs_block leafK := symRun {} (leafCode false) 6204 2
shrincs_block leafS := symRun {} (leafCode true) 24316 10
variable {sign : Bool} {s t : MachineState}
structure Entry (s : MachineState) (sign : Bool) (n k : Nat) : Prop extends Constants s where
 pc : s.pc = coefficient sign
 src : s.getReg .x10 = 0x2000
 answers : s.getReg .x12 = limb n
 start : s.getReg .x8 = 0x5000
 count : s.getReg .x30 = BitVec.ofNat 64 k
end Alias29.U2752.LeafPoly
