import ReaderLinkKeyOwner2752
import ReaderLinkTopCalls2752
namespace Alias29.U2752.Top.Mem
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC)
open SignerLog.HT3Walk (liveCall)
open Signer.Scan (chosenPair)
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000


def FailedResult (t : MachineState) (o : Option (Tree × Tree)) (_ : ExecCost) : Prop :=
  returnedPC t ∧ (o = none → t.getReg .x10 = 0)

theorem sign_flag {ls : List Leaf} {s : MachineState} (seek : sign_retrySeek ls s) :
    SimRun restricted s (fullPass (triples ls)) (rootBound + retrySteps + 10) FailedResult := by
  refine (sign_terminal seek).then_steps_var (M := 10) ?_
  rintro z o c ⟨term,sv⟩ _
  obtain ⟨t,n,steps,le,out⟩ := liveCall.finish term sv
  refine ⟨n,n,t,le,steps,out.pc.trans (by decide),?_⟩
  intro miss
  subst o
  exact out.flag

#print axioms sign_flag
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
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000


open SignerLog.HT3Clear (returnedPC dualTrace quietRestricted builderList silentSim restrictedTrace)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false


theorem failed_top_path {sk : SecretKey} (m : Message) {h : Hash}
    (miss : evalWithAnswerFn h (root scanFull sk) = none) :
    ∃ t n, Prefix image h returnedPC (treeState (tailEntry sk m)) t n ∧
      TracePrefix h returnedPC (treeState (tailEntry sk m)) t n (calls h (root scanFull sk)) ∧
      t.pc = 0x1010 ∧ t.getReg .x10 = 0 := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨z,i,path,trace,seek⟩ := beforeTipList (s := treeState (tailEntry sk m)) rfl rfl rfl key h

  have sim := silentSim (Top.Mem.sign_flag seek) (fun _ _ _ post => post.1)
  obtain ⟨c,post⟩ := sim.eval h
  obtain ⟨j,_,last,seen⟩ := restrictedTrace h z (Top.Mem.rootBound + Top.Mem.retrySteps + 10)
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at seen
  have whole := path.trans last
  have list := trace.trans seen
  have eraseMap {α β : Type} (f : α → β) (p : OracleComp HashSpec α) :
      calls h (f <$> p) = calls h p := by
    rw [map_eq_bind_pure_comp,calls_bind]
    simp

  refine ⟨_,_,whole,?_,post.1,post.2 ?_⟩
  · rw [root,calls_bind,eraseMap]
    exact list
  · rw [root,evalWithAnswerFn_bind,evalWithAnswerFn_map] at miss
    change (evalWithAnswerFn h (Top.fullPass (triples (evalWithAnswerFn h (leaves sk))))).map
      scanFull.pair = none at miss
    exact Option.map_eq_none_iff.mp miss

#print axioms failed_top_path
end Alias29.U2752.LogCap.BootProof
