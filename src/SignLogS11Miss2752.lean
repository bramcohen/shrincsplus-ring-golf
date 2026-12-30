import SignLogA5Actual2752
import SignLogCapIssueMiss2752

/-! Keep the negative result flag at the actual first return. See S11Outer2752. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC)
open SignerLog.HT3Walk (liveCall)
open Signer.Scan (chosenPair)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

theorem outerMissSim {ls : List Leaf} {s : MachineState} (seek : sign_retrySeek ls s) :
    SimRun restricted s (fullPass (triples ls)) (rootBound + retrySteps + 10)
      (fun t o _ => returnedPC t ∧ (o.map scanFull.pair = none → t.getReg .x10 = 0)) := by
  refine (sign_terminal seek).then_steps_var (M := 10) ?_
  rintro z o c ⟨term,sv⟩ _
  obtain ⟨t,n,steps,le,out⟩ := liveCall.finish term sv
  refine ⟨n,n,t,le,steps,out.pc.trans (by decide),?_⟩
  intro miss
  cases o with
  | none => exact out.flag
  | some _ => cases miss

#print axioms outerMissSim
end Alias29.U2752.Top.Mem

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull leaves triples scan_queries root_narrow)
open Alias29.U2752.Top.Mem (sign_retrySeek sign_initial_seek sign_full)
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.HT3Walk (liveCall)
open SignerLog.HT3Clear (CommonPrefix commonSteps commonBuilder)
open SignerLog.Scan.TargetStages (visit scan_common)
open Uniform2752.Asked (calls_subset_footprint)
open Uniform2752.KeyTreeSep (footprint_of_qall)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open SignerLog.CapIssue (TopMiss top_miss)

theorem outerMiss (sk : SecretKey) (m : Message) (h : Hash)
    (miss : evalWithAnswerFn h (root scanFull sk) = none) :
    TopMiss (tailEntry sk m) h := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨z,i,path,seek⟩ := beforeTip (s := treeState (tailEntry sk m)) rfl rfl rfl key h
  obtain ⟨t,n,c,walk,pc,post⟩ := SignerLog.HT3Clear.commonSim (h := h)
    (Top.Mem.outerMissSim seek) (fun _ _ _ post => post.1) (by
      intro q hq
      exact footprint_of_qall _ _ (scan_queries scan_common (triples (evalWithAnswerFn h (leaves sk))))
        q (calls_subset_footprint h _ _ hq))
  rw [root,evalWithAnswerFn_bind,evalWithAnswerFn_map] at miss
  exact top_miss (sk := sk) (m := m) (path.trans walk).1 pc (post.2 miss)

#print axioms outerMiss
end Alias29.U2752.LogCap.BootProof
