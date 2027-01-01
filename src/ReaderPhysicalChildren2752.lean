import ReaderPhysicalChoice2752
import SignLogA5ColdMenu2752
import Uniform2752NonceSquareTable

/-! ReaderPhysicalNonce2752.md. Recover the two stored square coordinates. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Reveal.Opening (Row)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk (Width)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (SquareTable)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem Front.tableHigh {x : Paid} {d w u z a b : MachineState} {y : ℕ}
    (f : Front x d w y u z a b) : Stores.Menu.High x.entry a := by
  intro v hv
  exact (f.pair.first.ready.retry v (.inr hv)).trans
    ((f.ring.keep v (.inl (.inr hv))).trans (x.scan.carry.high v hv))

theorem KeptCopy.tableHigh {a s : MachineState} (cp : KeptCopy a s) :
    Stores.Menu.High a s := fun z hz => cp.inputs z (.inr (.inr (.inr hz)))

namespace Cache
variable {h : Height} {L : Finset (Slot h)} {a s : MachineState} {p : Place}
  {q : Hash} {o : Fin h.count} {i : Fin 2} {k : Fin 25}

theorem History.squareChildren (hist : History q p a L s) (ok : SquareTable.Correct a)
    (live : halfSlot o i k ∈ L) :
    ∃ l r : Fin 5, l.val = Width.coord k.val false ∧ r.val = Width.coord k.val true ∧
      quarterSlot o i 0 l ∈ L ∧ quarterSlot o i 1 r ∈ L ∧
      Row.quarter.child s (addrOf (halfSlot o i k)) false = addrOf (quarterSlot o i 0 l) ∧
      Row.quarter.child s (addrOf (halfSlot o i k)) true = addrOf (quarterSlot o i 1 r) := by
  rcases hist.born _ live with e|e
  · obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := e
    exact (distinctSlots eq.symm).elim
  · obtain ⟨u,v,m,l,r,hdr,b,c,d,eq,_,cp,hl,hr,nl,nr,ln,mem,_,_,out,keep,_⟩ := e
    obtain ⟨eu,ev,em⟩ := halfUnique eq
    subst u
    subst v
    subst m
    have meta := (keep 48 (by decide)).trans (out.links.trans (congrFun mem _))
    exact ⟨l,r,nl.symm.trans ((commonNonce cp.tableHigh k.isLt (by decide : 0 < 2)).trans
      (ok k false)),nr.symm.trans ((commonNonce cp.tableHigh k.isLt (by decide : 1 < 2)).trans
      (ok k true)),hl,hr,linkedReads ln meta⟩

#print axioms History.squareChildren
end Cache
#print axioms Front.tableHigh
#print axioms KeptCopy.tableHigh
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
