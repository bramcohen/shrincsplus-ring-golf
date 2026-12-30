import Uniform2752NonceEarliest
import ReaderInstalledWriter2752

/-! Payments on the real banked scan, including failed visits. See NonceRun2752.md. -/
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

theorem selectedPlace (height : w.P.h = 197) (token : w.P.T = 75723)
    {tag : Uniform2752.Digest.Mark} {fs : Uniform2752.Loop.History P}
    {i : ℕ} {p : P} {z : Signature CappedWriter.size} (hi : i < 2^25)
    (sel : selectPhys tag fs (answer (tailEntry w.sk m) w.h i) = some p)
    (salt : Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h i) :
    w.place m z = p := by
  have loaded : Uniform2752.Loop.Loaded (tailEntry w.sk m) m :=
    (_root_.Alias29.Images.StartupGuard.initial_inputs SignerLog.sub w.sk m rfl rfl
      SignerLog.layout_ok SignerLog.size_lt_limit).message
  have eq := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) w.h
    (2^25 - 1 - i) (by omega)
  rw [show 2^25 - (2^25 - 1 - i + 1) = i by omega] at eq
  unfold CappedWriter.Trial.place
  rw [salt]
  have query : Issued.SplitSalt.ask m (saltAt (tailEntry w.sk m) w.h i) =
      SaltWire.index (tailEntry w.sk m) w.h i := eq
  rw [query]
  exact Uniform2752.Digest.Payment.read_pick height token (selectPhys_some sel).1

theorem bankPay (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanB (tailEntry w.sk m) tree w.h (mark pair) fs i j s) :
    w.place m z ∈ payments w.sk m w.h (mark pair) fuel i j fs := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arr.scan scan.1 step
    rw [payments,if_pos scan.1.live]
    rcases route with ⟨miss,cut⟩ | ⟨p,sel,pay⟩
    · change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = none at miss
      rw [miss]
      exact ih (by omega) here (live_cut here run halt cut)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    rw [sel]
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,out⟩
    · obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      apply List.mem_cons_of_mem
      change evalWithAnswerFn w.h (visit w.sk m (saltAt (tailEntry w.sk m) w.h i)
        (answer (tailEntry w.sk m) w.h i) p) = _ at bad
      rw [bad]
      exact ih (i := i+1) (by omega) atE next
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.arrived) out.offer
      rw [buf] at salt
      exact List.mem_cons.mpr (.inl (selectedPlace w height token hi sel salt))

#print axioms selectedPlace
#print axioms bankPay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
