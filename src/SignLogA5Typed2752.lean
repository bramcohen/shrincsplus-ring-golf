import SignLogA5Physical2752

/-! Select both typed paths without identifying their HT0 alternatives.
See SignLogA5Slots2752.md and SignLogA5OwnerBanks2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (HeadTrail OwnerInputs)
open PathWire (profile ownerRow observed Linked Siblings MenuLinks)
open OwnerCodec (tip)
open Reveal.Opening (Row half quarter record)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def menuBounds (t : MachineState) : Prop :=
  (OwnerCodec.bytes (record t (Row.half.sibling t (t.getReg .x17)))).toNat < 2^121 * 131 ∧
  (OwnerCodec.bytes (record t (Row.quarter.sibling t (half t)))).toNat < 2^121 * 131 ∧
  (t.getWord32 (quarter t + 48)).toNat < 5

theorem menuBounds.opening {s : MachineState} {r : ℕ} {ps : Lower.Pairs}
    (bounds : menuBounds (tip r ps s)) (choices : nextBank .ht0 s) :
    HeadTrail.Opening (tip r ps s) :=
  ⟨bounds.1,bounds.2.1,bounds.2.2,tipChoices choices r ps⟩

def Paid.rowIndex (x : Paid) := ownerRow x.a (profile x.p)
def Paid.paths (x : Paid) (s : MachineState) := observed (profile x.p) x.rowIndex s

structure ChosenOffer (x : Paid) (s t : MachineState) : Prop where
  pair : Pair (regs s)
  links : Linked (profile x.p) x.rowIndex s
  menu : MenuLinks (tip x.rowIndex (x.paths s) s)
  small : Siblings (profile x.p) x.rowIndex (x.paths s) s
  bounds : menuBounds (tip x.rowIndex (x.paths s) s)
  done : Done (OwnerFinish.tree (PathWire.owner (profile x.p))) s t (x.h (query s))
  hit : t.getReg .x10 = 1

theorem Front.typed {x : Paid} {d w u s a b l r t v : MachineState} {y : ℕ}
    (f : Front x d w y u s a b) (launch : Launch x d w) (init : nextBank .ht0 x.v)
    (left : OwnerInputs a l) (right : OwnerInputs b r)
    (lh : highFrame a l) (rh : highFrame b r)
    (first : ChosenOffer x l t) (second : ChosenOffer x r v) :
    Typed t ∧ Typed v := by
  have ring := f.ringFields (profile x.p)
  obtain ⟨physical,model⟩ := f.choicePair init lh rh
  have bounds := f.sources launch ring left (first.bounds.opening physical)
  exact ⟨((f.saved launch).menu left).typed (hash := x.h) (f.header left) first.done
      first.hit first.pair first.links first.menu first.small (bounds.ranges _),
    (f.pair.prepared.move right).typed (hash := x.h) second.pair second.links second.menu
      second.small (f.modelFields ring right) (second.bounds.opening model) second.done second.hit⟩

#print axioms menuBounds.opening
#print axioms Front.typed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
