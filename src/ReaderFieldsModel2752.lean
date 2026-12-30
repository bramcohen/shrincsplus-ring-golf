import ReaderFieldsTemplate2752
import SignLogPhysicalOffer2752

/-! The indexed isolated offer with an arbitrary startup template. See R9aFields2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (FixedHead)
open PathWire (profile)
open PathWire.Selected (Offer)
open Stores.OwnerOffer (query)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {s t v w a b z : MachineState} {y : ℕ}

theorem TracedSearch.modelOffer
    (f : TracedSearch x.h x.p x.a x.r z ((ownerStart v x.r x.a x.p y).setPC 0x69cc) a b)
    (init : nextBank .ht0 v) (k : Held a b s t) (second : ChosenOffer x t w) :
    FixedHead s t ∧ Offer t w (profile x.p) x.rowIndex x.h x.r := by
  have high : highFrame v b := by
    intro q hq
    have lo : 0x70678 ≤ q.toNat := by omega
    refine (f.modelHigh q hq).trans ?_
    change (ownerStart v x.r x.a x.p y).getMem q = v.getMem q
    rw [ownerStart,install_above _ _ _ _ q lo,decode_above v x.r x.a x.p q lo]
  have bank := k.rh.next (high.next init)
  have ready := f.pair.prepared.move k.right
  have ring : RingFields (profile x.p) t := by
    intro i hi
    rw [k.right.triple i (by omega),f.pair.fixed i (by omega) (by omega) (by omega)]
    exact f.fields _ i hi
  have bound := ready.sources ring (second.bounds.opening bank)
  exact ⟨f.pair.fixed.move k.left k.right,ready.buffers.path,ready.header,second.done,
    second.hit,second.pair,second.links,second.menu,second.small,bound.ranges (x.h (query t)),
    ready.salt.lo,ready.salt.hi⟩

theorem Front.modelOffer {d u r : MachineState} (f : Front x d r y u z a b)
    (init : nextBank .ht0 x.v) (k : Held a b s t) (second : ChosenOffer x t w) :
    FixedHead s t ∧ Offer t w (profile x.p) x.rowIndex x.h x.r := by
  have ready := f.pair.prepared.move k.right
  have bank := (f.choicePair init k.lh k.rh).2
  have bounds := ready.sources (f.modelFields (f.ringFields _) k.right)
    (second.bounds.opening bank)
  exact ⟨f.pair.fixed.move k.left k.right,ready.buffers.path,ready.header,second.done,
    second.hit,second.pair,second.links,second.menu,second.small,bounds.ranges (x.h (query t)),
    ready.salt.lo,ready.salt.hi⟩

#print axioms TracedSearch.modelOffer
#print axioms Front.modelOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
