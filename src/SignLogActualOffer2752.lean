import SignLogActualPrior2752
import SignLogActualSiblings2752
import SignLogPhysicalOffer2752
import SignLogSelectedCuts2752

/-! From the A5 prior to one cut obligation. See SignLogActualSiblings2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (HeadTrail)
open PathWire (Span profile observed)
open PathWire.Selected (Offer Opp Tail)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem Front.actual {x : Paid} {a b d w u z s t i : MachineState} {y : ℕ}
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (k : Held a b s t)
    (g : Offer s i (profile x.p) x.rowIndex x.h x.r) :
    ∃ (pr : PathWire.Prior x.p d i) (o : Opp),
      pr.call2 = w ∧ pr.ring = z ∧
      (∀ j v, pr.earlier.Source x.rowIndex (observed (profile x.p) x.rowIndex s) j v →
        o.val j = HT3.value v.1 v.2) ∧
      ∀ path, Tail (profile x.p) x.rowIndex (observed (profile x.p) x.rowIndex s) i path →
        path = o.fields (profile x.p) := by
  obtain ⟨pr,c,r,_,lower⟩ := f.actualPrior launch ready
  have za : Span z a := fun q lo hi => f.pair.first.storage q (.inl (.inr ⟨lo,hi⟩))
  have last : Span a s := fun q lo hi => k.left q (by omega)
  let moved := pr.move ((za.trans last).trans g.done.path_span)
  obtain ⟨o,src,eq⟩ := g.actual moved launch.siblings lower
  exact ⟨moved,o,c,r,src,eq⟩

#print axioms Front.actual
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Opp Tail)
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 24000

theorem producer_of_fields {s y : MachineState} {a : Accepted} {r : ℕ} {h : Hash}
    {sa : Salt} {pk : PublicKey} (f : Offer s y (profileIndex a) r h sa) (o : Opp)
    (unique : ∀ path, Tail (profileIndex a) r
      (Signer.Scan.PathWire.observed (profileIndex a) r s) y path →
        path = o.fields (profileIndex a))
    (one : ∃ P D, Cuts h a (f.ok.head.attach (o.fields (profileIndex a))) pk P D) :
    Producer (a := a) f pk := by
  intro path tail
  rw [unique path tail]
  exact one

#print axioms producer_of_fields
end Alias29.U2752.Verifier.Reference.Selected
