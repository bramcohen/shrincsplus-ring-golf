import Uniform2752NonceOwnerSupport
import Uniform2752NonceMixedPeer

/-! See ReaderOwnerEndpoint2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnView)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Hot halfSlot)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Snapshot.AtOffer
variable {p : P} {r : Snapshot p} {x : Paid} {v i u b j : MachineState}

theorem actualReturn (a : r.AtOffer x v i) :
    r.Returns i ∧ r.height = height x.p ∧ ∀ z, Hot r.after z ↔ z ∈ r.kept := by
  obtain ⟨_,_,_,_,hit,view,_⟩ := a.run
  have obs : ReturnView x r.height r.after i := ⟨hit.height,hit.done⟩
  refine ⟨⟨fun o k => obs.flags (r.owner o,k),
    fun o t k bit _ => obs.links (halfSlot (r.owner o) t k) bit,?_⟩,hit.height,view.hot⟩
  intro o t
  have eq := obs.halfAt view (r.owner o) t
  rw [a.place] at eq
  exact eq

theorem atEndpoint (a : r.AtOffer x v i) (pair : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.PairedHit x u b i j) :
    r.Returns j ∧ (Ordered.endpoint p b j).Covered ∧
      r.present = (Ordered.endpoint p b j).present ∧ r.pick = (Ordered.endpoint p b j).pick := by
  have pos := a.place
  subst p
  obtain ⟨ret,size,hot⟩ := a.actualReturn
  exact ⟨ret.mixedPeer size pair,ret.mixedControl size pair hot (r.covered a.real)⟩

#print axioms actualReturn
#print axioms atEndpoint
end Snapshot.AtOffer
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
