import Uniform2752JoinGrid
import Uniform2752JoinPaths
import Uniform2752JoinReadyInner
import Uniform2752JoinReadyLeaf

/-! From the last seek through every lower output list and the ordered
root callback loop. Paths are required on the emitted arrays only. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open RingRows (Run)
open JoinSweep (buffer cost CanFinish)
open LowerFrames (seekPC)
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {l : Layer} {plan : Plan} {p : Place}

variable {q : Hash}

theorem at_root (localRun : ∀ j, 2 ≤ j → j < LowerFrames.count l → CanFinish plan l q s j)
    (pc : s.pc = seekPC l) (frame : s.getReg .x4 = w (LowerFrames.base (LowerFrames.count l-1)))
    (mode : s.getReg .x7 = 1) (root : s.getReg .x6 = 0x92040)
    (ports : TopHash.Ports s) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Run q s t (JoinSweep.cost plan.charge (LowerFrames.count l-2)) ∧ Transfer s t ∧
      Started l t t ∧ Cursor l s 1 t ∧ Suffix l plan.child plan.label 1 t ∧
      JoinSweep.Forest l plan.child 1 t := by
  obtain ⟨u,path,cur,all⟩ := JoinSweep.batch localRun pc frame mode root ports
  exact ⟨u,path,returned_transfer path cur,returned_start cur ctrl,cur,all⟩

theorem finish_root (path : Run q s t (JoinSweep.cost plan.charge (LowerFrames.count l-2)))
    (tr : Transfer s t) (started : Started l t t) (cur : Cursor l s 1 t)
    (all : Suffix l plan.child plan.label 1 t)
    (kids : read s (0x92040+16) = 0x92080)
    (paths : Paths p l t (pointers (plan.child 2)) (pointers (plan.child 3)))
    (env : Environment l s) :
    ∃ u j, Run q s u (JoinSweep.cost plan.charge (LowerFrames.count l-2)+j) ∧ j ≤ slots s ∧ End p l s u := by
  have grid := root_grid (plan := plan) cur all kids paths
  obtain ⟨u,j,next,bound,ret⟩ := run q grid started (tr.env env)
  exact ⟨u,j,path.trans next,by rw [← tr.slots_eq];exact bound,ret.pre tr.frame⟩

theorem run_all (localRun : ∀ j, 2 ≤ j → j < LowerFrames.count l → CanFinish plan l q s j)
    (pc : s.pc = seekPC l) (frame : s.getReg .x4 = w (LowerFrames.base (LowerFrames.count l-1)))
    (mode : s.getReg .x7 = 1) (root : s.getReg .x6 = 0x92040)
    (ports : TopHash.Ports s) (ctrl : s.getReg .x3 = 0xb2000)
    (kids : read s (0x92040+16) = 0x92080) (env : Environment l s) (p : Place) :
    ∃ u j, Run q s u (JoinSweep.cost plan.charge (LowerFrames.count l-2)+j) ∧ j ≤ slots s ∧ End p l s u := by
  obtain ⟨t,path,tr,started,cur,all,edges⟩ := at_root localRun pc frame mode root ports ctrl
  exact finish_root (plan := plan) path tr started cur all kids (root_paths p all edges) env

#print axioms run_all
#print axioms at_root
#print axioms finish_root
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
