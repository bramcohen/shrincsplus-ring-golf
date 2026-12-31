import LeafAllLeaves
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat}
def groupSteps (m : Mode) (g : Nat) :=
 conversionSteps g + (ordinarySteps m g * LeafMark.size g + extra g)
def groupCycles (m : Mode) (g : Nat) :=
 conversionCycles g + (ordinaryCycles m g * LeafMark.size g + extra g)
def groupCalls (g : Nat) := 923 * LeafMark.size g
def groupRegs := conversionRegs ++ leafRegs
end Alias29.U2752.LeafAll
