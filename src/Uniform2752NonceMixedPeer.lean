import ReaderPhysicalPaired2752
import Uniform2752NonceEndpointControl

/-! Observe the actual peer using only its callback frame. See NonceMixedPeer2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid ReturnView PeerView)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Hot halfSlot)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem Snapshot.Returns.mixedPeer {x : Paid} {a b i j : MachineState}
    {r : Snapshot x.p} (left : r.Returns i) (size : r.height = height x.p)
    (pair : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.PairedHit x a b i j) : r.Returns j := by
  obtain ⟨h,A,c,L,s,t,eq,view,_,roots,_,done,_,book,other,_⟩ := pair
  have same : h = r.height := eq.trans size.symm
  clear eq
  subst h
  have first : ReturnView x r.height s i := ⟨size,done⟩
  have peer : PeerView x r.height A c L s t j := ⟨size,view,roots,book,other⟩
  refine ⟨?_,?_,?_⟩
  · intro o k
    exact (left.flags o k).trans ((first.flags (r.owner o,k)).symm.trans (peer.flags (r.owner o,k)))
  · intro o u k side hot
    let z := halfSlot (r.owner o) u k
    have before : Hot s z := (first.flags z).mpr ((left.flags o z.2).mp hot)
    exact (left.links o u k side hot).trans ((first.links z side).symm.trans
      (peer.links z (by simp only [z,halfSlot]; omega) before side))
  · intro o u
    exact (left.roots o u).trans ((first.halfAt view (r.owner o) u).symm.trans
      (peer.halfAt (r.owner o) u))

theorem Snapshot.Returns.mixedControl {x : Paid} {a b i j : MachineState}
    {r : Snapshot x.p} (left : r.Returns i) (size : r.height = height x.p)
    (pair : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.PairedHit x a b i j) (hot : ∀ z, Hot r.after z ↔ z ∈ r.kept)
    (cov : r.Covered) :
    (Ordered.endpoint x.p b j).Covered ∧ r.present = (Ordered.endpoint x.p b j).present ∧
      r.pick = (Ordered.endpoint x.p b j).pick := by
  have right := left.mixedPeer size pair
  have out := Ordered.returns x.p b j
  exact ⟨Snapshot.coveredOfHot right out hot (Ordered.kept x.p b j) cov,
    Snapshot.controlOfHot right out hot (Ordered.kept x.p b j) cov⟩

#print axioms Snapshot.Returns.mixedPeer
#print axioms Snapshot.Returns.mixedControl
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
