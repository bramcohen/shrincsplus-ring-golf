import ReaderInstalledForwardLine2752
import ReaderInstalledForwardSearch2752
import SignLogRingReadSearch2752

/-! See ReaderInstalledProducer2752 §40. -/
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
variable {s t : MachineState} {h : Hash} {d j n i : ℕ}

theorem ForwardLine.erase (path : ForwardLine h d j n s i t) :
    Line h d j n s i t := by
  induction path with
  | zero => exact .zero
  | succ _ col ih => exact .succ ih col.erase

theorem ForwardRowWay.erase (row : ForwardRowWay h d j s t) :
    RowWay h d j s t := by
  obtain ⟨a,e,pre,tags,post,line,bounds⟩ := row.turn
  exact ⟨row.frame,a,e,pre,tags,post,line.erase,bounds⟩

theorem ForwardDescentLog.erase (path : ForwardDescentLog h d j s t) :
    DescentLog h d j s t := by
  induction path with
  | done => exact .done
  | step row _ ih => exact .step row.erase ih

#print axioms ForwardLine.erase
#print axioms ForwardRowWay.erase
#print axioms ForwardDescentLog.erase
end Alias29.U2752.Signer.Scan.RingRows.Twin

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
theorem ForwardStored.erase {h : Hash} {p : Place} {entry s t : MachineState}
    (log : ForwardStored h p entry s t) : StoredLog h p s t := by
  obtain ⟨_,v,⟨a,e,meta,input,path,last,out⟩,kept⟩ := log
  exact ⟨v,⟨a,e,meta,input,path.erase,last,out⟩,kept⟩

#print axioms ForwardStored.erase
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
