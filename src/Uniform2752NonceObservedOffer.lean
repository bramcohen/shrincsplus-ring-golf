import Uniform2752NonceMixedReached
import Uniform2752NonceFocusedReplay
import ReaderPhysicalSuccess2752

/-! NonceObservedOffer2752. -/
open Uniform2752.Reader.PM (Zeros)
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

theorem observedOffer {d w u : MachineState} {z : Zeros x.p} {h : Hash}
    {U : Prop} {r : Snapshot x.p}
    (launch : Launch x d w) (cut : Payment.RingCut x d w u)
    (start : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h = vectorAt x.p z h)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → h Q = x.h Q)
    (yes : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p z h b U = some r) : HasOffer x := by
  have ready := cut.facts.2.1
  obtain ⟨s,a,b₀,f,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨i,j,_,_,left,_,alt⟩ := f.receipts launch ready rows
  rcases alt with ⟨⟨q,n,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨retry,eq⟩,_⟩
  · exact ⟨q,i,d,w,u,s,a,b₀,launch,cut,f,n,m,pre,post,sel⟩
  · subst k
    have no := f.mixedZero (g := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p z h) launch rows left.1 retry start high
      (same.trans (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector z h).symm)
      (fun q pub => (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame z h (.inl pub)).trans (agree q pub))
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at yes
    obtain ⟨n,ok,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome yes
    exact absurd ⟨n,ok.1⟩ no

#print axioms observedOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
