import SignLogA5OwnerTables2752
import SignLogA5OfferStep2752

/-! State preserved from the first paired seeks. See SignLogA5OfferPair2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogCap.OwnerPass (pad credit offerFrame)
open Attached.Route (OwnerInputs)
open Stores.OwnerOffer (count Outside)
open Stores.OwnerOffer.Callback (Away)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

structure Held (a b s t : MachineState) : Prop where
  left : OwnerInputs a s
  right : OwnerInputs b t
  lh : highFrame a s
  rh : highFrame b t
  ltables : HasCounts s
  rtables : HasCounts t
  number : count t = count s
  pads : t.getMem 0x18f8 = s.getMem 0x18f8
  small : pad s < 14
  lp : s.getMem 0x100008 = a.getMem 0x100008
  rp : t.getMem 0x100008 = b.getMem 0x100008

variable {a b s t l r : MachineState}

theorem Front.held {x : Paid} {d w u z : MachineState} {y : ℕ}
    (f : Front x d w y u z a b) : Held a b a b :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    f.tables.1,f.tables.2,f.fresh.2.1.trans f.fresh.1.1.symm,
    f.fresh.2.2.trans f.fresh.1.2.symm,by rw [f.fresh.1.amount.2.1]; decide,rfl,rfl⟩

structure Preserved (s l : MachineState) : Prop where
  low : OwnerInputs s l
  high : highFrame s l
  tables : countFrame s l
  pos : l.getMem 0x100008 = s.getMem 0x100008

theorem Held.move (h : Held a b s t) (p : Preserved s l) (q : Preserved t r)
    (number : count r = count l) (pads : r.getMem 0x18f8 = l.getMem 0x18f8)
    (lim : pad l < 14) : Held a b l r :=
  ⟨h.left.trans p.low,h.right.trans q.low,
    fun i hi => (p.high i hi).trans (h.lh i hi),fun i hi => (q.high i hi).trans (h.rh i hi),
    counts _ _ h.ltables p.tables,counts _ _ h.rtables q.tables,number,pads,lim,
    p.pos.trans h.lp,q.pos.trans h.rp⟩

theorem Preserved.callback (p : offerFrame s l) : Preserved s l :=
  ⟨p.low,p.high,p.counts,p 0x100008 (by unfold Away Outside; decide) (by decide)⟩

structure OwnerQuiet (s l : MachineState) : Prop extends Preserved s l where
  number : count l = count s
  pads : l.getMem 0x18f8 = s.getMem 0x18f8

theorem OwnerQuiet.cost (p : OwnerQuiet s l) : credit l = credit s := by
  unfold credit LogCap.OwnerPass.slots pad
  rw [p.number,p.pads]

theorem Held.quiet (h : Held a b s t) (p : OwnerQuiet s l) (q : OwnerQuiet t r) : Held a b l r := by
  apply h.move p.toPreserved q.toPreserved (q.number.trans (h.number.trans p.number.symm))
    (q.pads.trans (h.pads.trans p.pads.symm))
  unfold pad
  rw [p.pads]
  exact h.small

#print axioms Front.held
#print axioms Held.move
#print axioms Preserved.callback
#print axioms OwnerQuiet.cost
#print axioms Held.quiet
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
