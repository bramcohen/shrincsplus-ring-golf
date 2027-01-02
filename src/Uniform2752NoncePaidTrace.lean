import R9aPaymentKept2752
import Uniform2752NonceReachedCatalog
import R9aPaymentTraced2752

/-! The same receipt supplies the issued bytes and all three actual searches.
See ReaderTracedReceipt2752. -/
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
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived dispatch_kept_exact)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_offer from_result live_cut)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ScanKept PaidKept tracedPaidSplit TracedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.Images.FieldTree (Node)
open Uniform2752.GiveUp.Phys (selectPhys selectPhys_some)
open _root_.Alias29.Contest
attribute [local irreducible] _root_.Alias29.Contest.SaltWire.index
variable {m : Message} {tree T : MachineState} {pair : Node × Node}


open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ReturnedOffer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal outerMiss topAgreement)
section
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Digest (pick)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (FailedAt)
open _root_.Alias29.U2752.SignerLog.Scan (failedStage)
namespace BankHistory

def TracedWinner (m : Message) (b : Node × Node) (z : Signature CappedWriter.size) :=
  ∃ i < 2^25, Signer.IssueWire.wire.salt z = saltAt (tailEntry w.sk m) w.h i ∧
    picked w m b i = some (w.place m z) ∧ Earlier w m b i ∧
    ∃ (x : Paid) v t, x.sk = w.sk ∧ x.h = w.h ∧ x.m = m ∧ x.roots = b ∧
      x.i = i ∧ x.p = w.place m z ∧ Arrived x.entry x.h x.t ∧ PaidKept x ∧ TracedOffer x v t

theorem bankTracedWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (boot : LogCap.BootProof.Returned w.sk m w.h pair tree)
    (run : Arrived (tailEntry w.sk m) w.h T) (halt : Issued.Halt im T)
    {z : Signature CappedWriter.size}
    (buf : ShrincsGolf.readOutput SignerLog.sub.sizes SignerLog.sub.layout .sign T = z)
    (fuel : ℕ) {i j : ℕ} {fs : Uniform2752.Loop.History P} {s : MachineState}
    (bound : i + fuel = 2^25) (arr : Arrived (tailEntry w.sk m) w.h s)
    (scan : ScanKept (tailEntry w.sk m) tree w.h (mark pair) fs i j s) (prior : Past w m pair i fs) :
    TracedWinner w m pair z := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_kept_exact scan
    have here := arr.scan scan.1 step
    rcases route with ⟨miss,cut⟩ | ⟨p,sel,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (prior.skip miss)
    change selectPhys (mark pair) fs (answer (tailEntry w.sk m) w.h i) = some p at sel
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨w.sk,m,w.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,sel,pay⟩
    rcases tracedPaidSplit x scan.2.small with ⟨row,t,failed,kept,bad⟩ | ⟨v,t,out⟩
    · have save := failed
      obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_kept_exact LogCap.installed (scan.2.move kept.kept) zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next (prior.fail sel (failedStage row)
        (fun v eq => ⟨x,row,t,rfl,rfl,rfl,rfl,here,save,bad,eq⟩))
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans out.1.arrived) out.1.offer
      rw [buf] at salt
      have pos := selectedPlace w height token hi sel salt
      refine ⟨i,hi,salt,?_,prior.past,x,v,t,rfl,rfl,rfl,rfl,rfl,pos.symm,here,⟨scan.2⟩,out⟩
      rw [pos]
      exact (selectPhys_some sel).1


theorem issuedTracedWinner (height : w.P.h = 197) (token : w.P.T = 75723)
    {m : Message} {z : Signature CappedWriter.size}
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    TracedWinner w m pair z := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h pair top).returned
  obtain ⟨arr,scan,_,_⟩ := boot.arrivedKept top
  exact bankTracedWinner w height token top boot run halt buf (2^25) (i := 0) rfl arr scan start

#print axioms bankTracedWinner
#print axioms issuedTracedWinner
end BankHistory
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling


namespace ReturnChoice.Source
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
variable {V : Type} {D : Finset Query} {s : Source V} {w : Trial Empty}
    {m : Message} {z : Signature size}

theorem paidAtTop (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l ∧ PaidKept l.x ∧ OrdinaryRows l.x l.a := by
  obtain ⟨j,hj,salt,_,_,x,v,i,sk,h,em,roots,idx,pos,here,paid,offer,details⟩ :=
    BankHistory.issuedTracedWinner w height token top out
  obtain ⟨d,g,u,z₀,a,b,right,y,r,head,front,launch,held,trace,rows⟩ := details
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  have path : Arrived x.entry x.h T := by
    unfold Paid.entry
    rw [sk,h,em]
    exact run
  have bytes := head.buffer front launch held x.rootWords path halt (here.trans offer.arrived)
  let l : Receipt := ⟨x,d,g,u,z₀,a,b,v,i,right,y,r,here,offer,head,front,launch,held⟩
  refine ⟨l,⟨sk,h,em,roots,pos,?_,?_,bytes.trans (congrArg some buf)⟩,trace,paid,rows⟩
  · change x.r = Signer.IssueWire.wire.salt z
    rw [Paid.r,Paid.entry,sk,h,em,idx,salt]
  · change x.a.toFin = (w.h (msg (Signer.IssueWire.wire.salt z) m)).toFin
    rw [Paid.a,Paid.entry,sk,h,em,idx,salt,queryAt w m hj] <;> rfl

theorem tracedAtTop (height : w.P.h = 197) (token : w.P.T = 75723)
    (top : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some s.pair)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l := by
  obtain ⟨l,atQ,trace,_⟩ := paidAtTop (s := s) height token top out
  exact ⟨l,atQ,trace⟩

theorem Reached.producePaid (a : s.Reached D w m z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l ∧ PaidKept l.x ∧ OrdinaryRows l.x l.a :=
  paidAtTop (s := s) (w := w) (m := m) (z := z)
    (by rw [a.fit.1] <;> rfl) (by rw [a.fit.1] <;> rfl) a.fit.2.2.2.1 a.out

theorem paidTracedOf (fit : s.Fits D w)
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l :=
  tracedAtTop (s := s) (w := w) (m := m) (z := z)
    (by rw [fit.1] <;> rfl) (by rw [fit.1] <;> rfl) fit.2.2.2.1 out

theorem produceReached (s : Source V) (D : Finset Query) : s.Produces D :=
  fun _ fit _ _ out _ => paidTracedOf fit out

theorem Reached.catalogOfComparisons (a : s.Reached D w m z)
    (compare : s.ReachedComparisons D) : s.CatalogProof D w m z (s.reachedTable D) :=
  a.catalog (paidTracedOf a.fit a.out) compare

#print axioms paidAtTop
#print axioms Reached.producePaid
#print axioms tracedAtTop
#print axioms paidTracedOf
#print axioms produceReached
#print axioms Reached.catalogOfComparisons
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
