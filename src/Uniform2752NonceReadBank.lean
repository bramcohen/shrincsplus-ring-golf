import Uniform2752NonceReadRetry

/-! Localize a signer's deleted packet to a paid visit. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open RiscvZkvm.Rv64
open _root_.Alias29.U2752
open _root_.Alias29.U2752.LogCap (tailEntry answer saltAt)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_banked)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanB paidSplit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open _root_.Alias29.Contest
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index
variable {m : Message} {tree T : MachineState} {pair : Node × Node}
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (TopBank FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
variable {p : P} {zeros : Zeros p} {q : Query}

def VisitRead (p : P) (q : Query) : Prop :=
  ∀ x : Paid, TopBank x.old → x.p ≠ p → Arrived x.entry x.h x.t →
    ∀ t, Arrived x.entry x.h t → Issued.Halt im t → recurs im x.h q x.t →
    ∃ r v, FailedAt x r v ∧
      evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl (failedStage r) ∧
      recurs im x.h q v

theorem readBank (cut : CutCell p zeros q) (locality : VisitRead p q)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s)
    (read : recurs im w.h q s) :
    p ∈ payments w.sk m w.h (mark pair) fuel i j fs := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    have later := throughScan scan.1 step cut read
    rw [payments,if_pos scan.1.live]
    rcases route with ⟨miss,stop⟩ | ⟨r,sel,pay⟩
    · change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = none at miss
      rw [miss]
      exact ih (i := i+1) (by omega) here (live_cut here run halt stop) later
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some r at sel
    rw [sel]
    by_cases eq : r = p
    · exact List.mem_cons.mpr (.inl eq.symm)
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,r,top,boot,front,start,scan.1,sel,pay⟩
    obtain ⟨row,t,⟨path,back,zero,bank,_⟩,bad,late⟩ :=
      locality x scan.2 eq here T run halt later
    obtain ⟨e,again,stop,last⟩ := back.zeroRead LogCap.installed bank zero late
    have atE := (here.trans path).trans again
    have next := live_cut atE run halt stop
    apply List.mem_cons_of_mem
    change evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h i)
      (answer (tailEntry w.sk m) w.h i) r) = _ at bad
    rw [bad]
    exact ih (i := i+1) (by omega) atE next last

#print axioms readBank
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
