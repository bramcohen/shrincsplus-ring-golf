import Uniform2752NonceMixedAlignment
import Uniform2752NonceMixedObserved

/-! NonceOfferObservation2752. The success interface before installation. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros Snapshot)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def NormalizedOffer (input : ShrincsGolf.Input legacy2752.sizes .sign) : Prop :=
  ∀ (x : Paid) (v t b : MachineState), ReturnedOffer x v t →
    LocalSeek x.p (Payment.result x .ht0).2.2 b →
    Stores.Menu.High (initialState legacy2752 .sign input) b →
    ∀ U : Prop, U → ∃ r, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p (physicalZeros x.sk x.h x.p) x.h b U = some r

theorem NormalizedOffer.aligned {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (obs : NormalizedOffer input) {x : Paid} {v t b : MachineState}
    (out : ReturnedOffer x v t) {r : Snapshot x.p} (paid : r.ForPaid x)
    (real : r.Realized x.sk x.h) (seek : LocalSeek x.p (Payment.result x .ht0).2.2 b)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b) {U : Prop} (up : U) :
    ∃! e, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed x.p (physicalZeros x.sk x.h x.p) x.h b U = some e ∧
      r.present = e.present ∧ r.pick = e.pick := by
  obtain ⟨e,yes⟩ := obs x v t b out seek high U up
  exact ⟨e,⟨yes,mixedAlignment paid real seek high yes⟩,
    fun _ h => Option.some.inj (h.1.symm.trans yes)⟩

#print axioms NormalizedOffer.aligned
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
