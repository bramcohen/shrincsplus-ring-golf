import Uniform2752NonceMixedLaunch
import Uniform2752NonceMixedPeer
import Uniform2752NonceMixedExit

/-! NonceMixedReached2752. Compare the mixed run with the retained payment. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer.Callback (Back)
open Issue (ownerStop Prefix)
open Uniform2752.Reader.Prep.Measure.Owner (first At)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt Snapshot)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {x : Paid} {v t b : MachineState} {g : Hash}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem Front.mixedZero {d w u z a b₀ : MachineState} {y n : ℕ}
    (f : Front x d w y u z a b₀) (launch : Launch x d w) (rows : OrdinaryRows x a)
    (path : Prefix image x.h ownerStop z t n) (cut : RetryCut t .owner 49)
    (start : LocalSeek x.p y b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q) :
    ¬ first _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit g b := by
  obtain ⟨i,j,_,_,left,right,alt⟩ := Live.mixedLaunch f launch rows start high same agree
  rcases alt with ⟨_,back,_⟩|⟨_,back,_⟩
  · exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.noHit right.1 (backPC back) back.2
  obtain ⟨r,own,pc,zero⟩ := zeroCaller cut
  obtain ⟨l,eq⟩ := ownerHeight r own
  obtain ⟨_,go,_⟩ := f.actualTrace
  have e := (exitUnique path (go.1.trans left.1) ⟨⟨l,pc.trans eq⟩,.inl zero⟩
    ⟨backPC back,.inr back.2⟩).1
  subst i
  exact absurd (zero.symm.trans back.2) (by decide)

theorem ReturnedOffer.mixedReturn (out : ReturnedOffer x v t)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q) :
    ∃ a j n, good g ownerStop (.leaf x.p) b j n ∧
      Live.PairedHit x a b t j ∧ Back x.caller j 1 := by
  have offer := out.offer
  obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
  have typed : Issue.Opening.Typed t :=
    ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
  have done := typedPC typed
  obtain ⟨d,w,u,s,_,_,launch,cut,front,_,_,pre,post,_⟩ := out
  obtain ⟨z,a,b₀,f,rows⟩ := firstSeeksWithRows launch cut.facts.2.1
  obtain ⟨_,go,_⟩ := f.actualTrace
  obtain ⟨i,j,_,m,left,right,alt⟩ := Live.mixedLaunch f launch rows start high same agree
  have compare := exitUnique ((front.pre.trans pre).trans post)
    ((f.pre.trans go.1).trans left.1) ⟨done.1,.inr done.2⟩
  rcases alt with ⟨back,_⟩|⟨hit,back,ret,_⟩
  · have e := (compare ⟨backPC back,.inl back.2⟩).1
    subst i
    exact absurd (done.2.symm.trans back.2) (by decide)
  · have e := (compare ⟨backPC back,.inr back.2⟩).1
    subst i
    exact ⟨a,j,m,right,hit.2,ret⟩

theorem mixedReached {r : Snapshot x.p} (paid : r.ForPaid x) (real : r.Realized x.sk x.h)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q) :
    ∃ j n, good g ownerStop (.leaf x.p) b j n ∧ At _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit g b n ∧
      (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint x.p b j).Covered ∧ r.present = (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint x.p b j).present ∧
      r.pick = (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint x.p b j).pick := by
  obtain ⟨a,b₀,i,A,c,hit,view⟩ := paid
  obtain ⟨v,t,out,run⟩ := hit.run
  have eq := run.exactReturn
  subst t
  have obs : ReturnView x r.height r.after i := ⟨hit.height,hit.done⟩
  have left : r.Returns i :=
    ⟨fun o j => obs.flags (r.owner o,j),
     fun o u k side _ => obs.links (Cache.halfSlot (r.owner o) u k) side,
     fun o u => obs.halfAt view (r.owner o) u⟩
  obtain ⟨a',j,n,right,pair,ret⟩ := out.mixedReturn start high same agree
  exact ⟨j,n,right,_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.atOne right.1 (backPC ret) ret.2,
    left.mixedControl hit.height pair (Snapshot.hot_iff real) (r.covered real)⟩

#print axioms Front.mixedZero
#print axioms ReturnedOffer.mixedReturn
#print axioms mixedReached
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
