import Uniform2752NoncePrefixMask
import ReaderPhysicalTrial2752
import SignLogTargetTape2752

/-! Local visit arguments from Uniform2752NonceReturnPrior. See NonceReplayVisits2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs PanelData)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid FirstTrial)
open _root_.Alias29.U2752
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService.TicketRow (Key)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open BankHistory (Blocked)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

namespace ReturnChoice.Source.ReplayVisits
variable {V : Type} {s : Source V} {w : Trial Empty} {m : Message} {z : Signature size}
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Witness planOfRetained planOfRetained_failed)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.Digest (pick)

theorem notBlocked {p : P} {b : Node × Node} {sa : Salt} {a : BitVec 256}
    (sel : pick (mark b) a = some p)
    (win : evalWithAnswerFn w.h (visit w.sk m sa a p) = Sum.inr ()) :
    ¬ Blocked w m b p := by
  rintro ⟨x,row,t,sk,h,em,roots,_,_,bad,addr⟩
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness x.sk x.m (mark x.roots) x.h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    rw [sk,em,roots,h]
    exact ⟨(sa,a),sel,win⟩
  let plan := planOfRetained x.top x.returned live (fun _ => x.a) (fun _ => x.r)
  have hit : pick (mark x.roots) x.a = some x.p := (selectPhys_some x.selected).1
  have fail : plan.failed 0 (failedStage row) :=
    (planOfRetained_failed x.top x.returned live (fun _ => x.a) (fun _ => x.r)
      0 (failedStage row)).mpr ⟨x.p,hit,bad⟩
  have off : keep p = false := plan.excludes 0 x.p (failedStage row) hit fail p addr
  simp [keep] at off

theorem picks {l : Receipt} {q : Key} (a : l.At s w m q z) :
    pick (mark s.pair) l.x.a = some (w.place m z) := by
  rw [← a.roots,← a.place]
  exact (selectPhys_some l.x.selected).1

theorem won {l : Receipt} {q : Key} (a : l.At s w m q z) :
    evalWithAnswerFn w.h (visit w.sk m l.x.r l.x.a (w.place m z)) = Sum.inr () := by
  have win := l.offer.visitSuccess
  rw [a.hash,a.sk,a.message,a.place] at win
  exact win

#print axioms notBlocked
#print axioms picks
#print axioms won

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (off_agree visit_off)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (FirstTrial firstHash firstHash_off hasOffer_iff firstPaid)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (retainedIndexed)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open Count (Shot Reading shot_iff)
variable {sk : SecretKey} {h : Hash} {p : P} {b : Node × Node} {a d : BitVec 256}

theorem changeInput (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (next : pick (mark b) d = some p)
    {sa : Salt} (sb : Salt) (win : evalWithAnswerFn h (visit sk m sa a p) = Sum.inr ()) :
    evalWithAnswerFn h (visit sk m sb d p) = Sum.inr () := by
  obtain ⟨tree,boot⟩ := (topAgreement sk m h b top).returned
  let keep : P → Bool := fun u => decide (u = p)
  have live : ∀ u, keep u = true → ∃ y, Witness sk m (mark b) h u y := by
    intro u yes
    have eq : u = p := of_decide_eq_true yes
    subst u
    exact ⟨(sa,a),hit,win⟩
  have rows := retainedIndexed top boot live (fun _ => d) (fun _ => sb) (fun _ => True)
  exact (rows.tested 0 trivial next (show keep p = true by simp [keep])).2

theorem normalizedShot {x : Paid} (trial : FirstTrial x sk m h b a p)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (sa : Salt) :
    (∃ L : Reading p, Shot x L) ↔ evalWithAnswerFn h (visit sk m sa a p) = Sum.inr () := by
  rw [← shot_iff trial.place,hasOffer_iff trial.bank,trial.key,trial.msg,trial.hash,
    trial.digest,trial.place]
  have eq := (off_agree h (firstHash sk m h a) (fun _ ok => firstHash_off ok)
    (visit_off sk m x.r a p)).1
  rw [eq]
  exact ⟨changeInput top hit hit sa,changeInput top hit hit x.r⟩

theorem makeShot (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some b)
    (hit : pick (mark b) a = some p) (m : Message) :
    ∃ x : Paid, FirstTrial x sk m h b a p := by
  obtain ⟨x,k,e,g,r,i,j,f,l,u,bank⟩ := firstPaid m top hit
  exact ⟨x,k,e,g,r,i,j,f,l,u,bank⟩

#print axioms changeInput
#print axioms normalizedShot
#print axioms makeShot

end ReturnChoice.Source.ReplayVisits
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
