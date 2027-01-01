import SignLogA5SignFull2752

/-! Installed A5 cover from the two signer passes. See SignLogA5FullPass2752.md. -/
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

theorem beforeTip {sk : SecretKey} {s : MachineState} (pc : s.pc = 0x5808)
    (ra : s.getReg .x1 = 0x1010) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ z i, CommonPrefix h s z i ∧ sign_retrySeek (evalWithAnswerFn h (leaves sk)) z := by
  obtain ⟨v,entry,out⟩ := liveCall.call pc
  have index := (out.regs .x11 (by decide)).trans zero
  obtain ⟨t,builder,d⟩ := LeafAll.tree .sign out.pc index (out.seed key) h
  have inner := SignerLog.HT3Builder.within h out.pc index
  have leaf := commonBuilder (sk := sk) d inner builder rfl
  have ret : t.pc = 0x5818 := by rw [d.pc,out.ra]; rfl
  have link := d.saved.1.trans (out.saved.trans ra)
  have ix := d.saved.2.trans (out.index.trans zero)
  have records : ∀ f, f < 412 → Signer.HT3Marks.Triple t f
      ((triples (evalWithAnswerFn h (leaves sk))).getD f default) := by
    intro f hf
    have lt : f < (evalWithAnswerFn h (leaves sk)).length := by
      rw [(Top.leaves_shape h sk).1]
      exact hf
    apply Signer.HT3Coeff.triple_get lt
    rw [Signer.HT3Coeff.leaf_eq h sk hf]
    exact (Signer.HT3Coeff.returned d hf).triple
  obtain ⟨z,k,c,run,_,_,seek⟩ := sign_initial_seek _ ret link ix records
  exact ⟨z,_,((commonSteps entry).trans leaf).trans (commonSteps run),seek⟩

theorem topAgreement (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) : TopAgreement sk m h p := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨z,i,path,seek⟩ := beforeTip (s := treeState (tailEntry sk m)) rfl rfl rfl key h
  refine agreementFromSim path (sign_full seek) (fun _ _ _ post => post.1) ?_ ?_
  · intro q hq
    exact footprint_of_qall _ _ (scan_queries scan_common (triples (evalWithAnswerFn h (leaves sk))))
      q (calls_subset_footprint h _ _ hq)
  · intro t c post
    have narrow := root_narrow h sk pair
    rw [root,evalWithAnswerFn_bind,evalWithAnswerFn_map] at pair
    obtain ⟨hit,read⟩ := post.2 p pair
    exact ⟨hit,read.trans narrow⟩

theorem installedActualCover (sk : SecretKey) (m : Message) : CapActualCover sub visit sk m :=
  actualCoverOfAgreement (topAgreement sk m)

#print axioms beforeTip
#print axioms topAgreement
#print axioms installedActualCover
end Alias29.U2752.LogCap.BootProof
