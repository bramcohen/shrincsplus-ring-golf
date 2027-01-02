import SignLogA5RecordBounds2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem lowerReturnsTraced (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : LowerReturnsTraced x d w l y u s :=
  lowerReturnsOfRecordsTraced (recordBounds x.p l)

theorem lowerReturns (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : LowerReturns x d w l y u s :=
  (lowerReturnsTraced x d w l y u s).forget

variable {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}

theorem entryProduct (launch : Launch x d w) (entry : Entry x d w l y u s) :
    ProductAt x l y s :=
  (lowerReturns x d w l y u s).product launch entry

theorem entryReports (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
    Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l) :=
  reportsAtHash (lowerReturns x d w l y u s) launch entry f

#print axioms lowerReturnsTraced
#print axioms lowerReturns
#print axioms entryProduct
#print axioms entryReports
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
