import Uniform2752NonceTrackLaunch
import Uniform2752NonceNormalizedOffer

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer.Callback (Back)
open Issue (ownerStop Prefix)
open Uniform2752.Reader.Prep.Measure.Owner (first At)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt Snapshot snapshotOfReturned)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {x : Paid} {v t b : MachineState} {g : Hash}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem ReturnedOffer.trackedReturn (out : ReturnedOffer x v t)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q) :
    ∃ a j n, GoodAt x.p g (Cache.Hot (d := Attached.Route.height x.p) t) b j n ∧
      Live.PairedHit x a b t j ∧ Back x.caller j 1 := by
  have offer := out.offer
  obtain ⟨path,⟨l,r,n,ps,fields⟩,_⟩ := PathWire.Selected.witness offer
  have typed : Issue.Opening.Typed t :=
    ⟨l,r,n,ps,PathWire.profile x.p,offer.ok.head.attach path,fields⟩
  have done := typedPC typed
  obtain ⟨d,w,u,s,_,_,launch,cut,front,_,_,pre,post,_⟩ := out
  obtain ⟨z,a,b₀,f,rows⟩ := firstSeeksWithRows launch cut.facts.2.1
  obtain ⟨_,go,_⟩ := f.actualTrace
  obtain ⟨i,j,_,m,left,right,alt⟩ := Live.trackedLaunch f launch rows start high same agree
  have compare := exitUnique ((front.pre.trans pre).trans post)
    ((f.pre.trans go.1).trans left.1) ⟨done.1,.inr done.2⟩
  rcases alt with ⟨back,_⟩|⟨hit,back,ret,_,_,_,tracked⟩
  · have e := (compare ⟨backPC back,.inl back.2⟩).1
    subst i
    exact absurd (done.2.symm.trans back.2) (by decide)
  · have e := (compare ⟨backPC back,.inr back.2⟩).1
    subst i
    exact ⟨a,j,m,tracked,hit.2,ret⟩

theorem deterministic_normalized_observation (I : ShrincsGolf.Input legacy2752.sizes .sign) :
    NormalizedOffer I := by
  intro x v₀ t₀ b receipt start high U upper
  obtain ⟨r,real,paid⟩ := snapshotOfReturned receipt
  obtain ⟨a,b₀,i,A,c,hit,view⟩ := paid
  obtain ⟨v,t,out,run⟩ := hit.run
  have eq := run.exactReturn
  subst t
  have obs : ReturnView x r.height r.after i := ⟨hit.height,hit.done⟩
  have left : r.Returns i :=
    ⟨fun o j => obs.flags (r.owner o,j),
     fun o u k side _ => obs.links (Cache.halfSlot (r.owner o) u k) side,
     fun o u => obs.halfAt view (r.owner o) u⟩
  obtain ⟨a',j,n,right,pair,ret⟩ := out.trackedReturn
    (g := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p (physicalZeros x.sk x.h x.p) x.h) start high
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector (p := x.p) (physicalZeros x.sk x.h x.p) x.h).symm
    (fun _ pub => _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inl pub))
  obtain ⟨cov,same,_⟩ := left.mixedControl hit.height pair (Snapshot.hot_iff real) (r.covered real)
  exact ⟨_,right.observed real left hit.height
    (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.atOne right.1 (backPC ret) ret.2) upper cov same⟩

#print axioms ReturnedOffer.trackedReturn
#print axioms deterministic_normalized_observation
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
