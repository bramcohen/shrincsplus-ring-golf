import SignLogSelectedWitness2752
import SignLogA5OfferPair2752
import SignSaltMenus

/-! HT0 physical callback of SignLogLinkedProducer2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (slots credit Ready OfferAgreement)
open Stores.OwnerOffer (Tree Pair regs count query words)
open Stores.OwnerOffer.Callback (Done Resume Veto)
open Stores.Owner.Heap (PairedInventory)
open PathWire (Occupied profile Linked MenuLinks Siblings)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
variable {x : Paid} {a b d w u z s t : MachineState} {y : ℕ}
  {h : Stores.Owner.Height} {c : ℕ → ℕ}
open PathWire.Selected (Offer)

theorem Front.physicalOffer {i : MachineState} (f : Front x d w y u z a b)
    (launch : Launch x d w) (k : Held a b s t) (p : Roots h c s t)
    (reads : OfferReads x s) (dn : Done x.caller s i (x.h (query s)))
    (hit : i.getReg .x10 = 1) :
    Offer s i (profile x.p) x.rowIndex x.h x.r := by
  have salt := f.salt.seek f.pair.first.storage
  have bounds := f.sources launch (f.ringFields (profile x.p)) k.left
    (reads.bounds.opening (k.lh.next f.choicesAtSeek))
  exact ⟨(f.saved launch).menu k.left, f.header k.left, dn, hit,
    (p.agree f.pair.offer k).1, reads.links, reads.menu, reads.small,
    bounds.ranges (x.h (query s)), k.left.salt.1.trans salt.lo,
    k.left.salt.2.trans salt.hi⟩

#print axioms Front.physicalOffer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
