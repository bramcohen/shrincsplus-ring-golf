import Alias29RetryReport
import Alias29Cycles
namespace Alias29.Images.Loop
open Digest Hot Retry ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 3000
abbrev Sig := Bytes 2755
inductive Status where
 | stop
 | won (b : Sig)
 | miss (m : Miss)
abbrev Body := Word → Accepted → OracleComp HashSpec Status
def stepFuel := 130*7431667+992066495-596
def Guard := MachineState → Prop
end
end Alias29.Images.Loop
