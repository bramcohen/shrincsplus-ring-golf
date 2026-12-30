import ReaderOwnerSlots2752

/-! See ReaderOwnerSlots2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (row degree serial parent)
open Signer.MenuChain (load spec Done Triple)
open Uniform2752.Digest (Place)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L : Finset (Slot h)} {s a b c : MachineState}
  {q : Hash} {p : Place} {o u : Fin h.count} {i j v w : Fin 2} {k m : Fin 25}
  {l r : Fin 5} {H : Word}

theorem linkedReads (ln : HalfPath.Linked o i k l r b)
    (meta : s.getMem (addrOf (halfSlot o i k)+48) = b.getMem (addrOf (halfSlot o i k)+48)) :
    Row.quarter.child s (addrOf (halfSlot o i k)) false = addrOf (quarterSlot o i 0 l) ∧
    Row.quarter.child s (addrOf (halfSlot o i k)) true = addrOf (quarterSlot o i 1 r) := by
  have ho : o.val < 64 := by have := Stores.Owner.Heap.width h; omega
  constructor
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell _) s false]
    change (extractWord32 (s.getMem (addrOf (halfSlot o i k)+48)) 0).zeroExtend 64 = _
    rw [meta,halfAddr]
    have cl := Signer.MenuMiss.quarter_cell ho i.isLt (show 0 < 2 by decide) l.isLt
    exact (congrArg (BitVec.zeroExtend 64) ln.1).trans (cl.load32.trans (quarterAddr o i 0 l).symm)
  · unfold Row.child Row.addr
    rw [show Row.quarter.offset = 48 from rfl,quarter_word32 (cell _) s true]
    change (extractWord32 (s.getMem (addrOf (halfSlot o i k)+48)) 1).zeroExtend 64 = _
    rw [meta,halfAddr]
    have cr := Signer.MenuMiss.quarter_cell ho i.isLt (show 1 < 2 by decide) r.isLt
    exact (congrArg (BitVec.zeroExtend 64) ln.2).trans (cr.load32.trans (quarterAddr o i 1 r).symm)

theorem copyLoad (mem : c.mem = b.mem) (ptr : Word) : load c ptr = load b ptr := by
  unfold load MachineState.getMem
  rw [mem]

theorem History.halfRead (history : History q p a L s) (tag : Chain.Header p H)
    (live : halfSlot o i k ∈ L) :
    ∃ l r : Fin 5, quarterSlot o i 0 l ∈ L ∧ quarterSlot o i 1 r ∈ L ∧
      Loaded q H (parent o.val i.val) (degree a 0) 0 s (addrOf (halfSlot o i k))
        (load s (addrOf (quarterSlot o i 0 l))) (load s (addrOf (quarterSlot o i 1 r))) ∧
      Row.quarter.child s (addrOf (halfSlot o i k)) false = addrOf (quarterSlot o i 0 l) ∧
      Row.quarter.child s (addrOf (halfSlot o i k)) true = addrOf (quarterSlot o i 1 r) := by
  rcases history.born _ live with e|e
  · obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := e
    exact (distinctSlots eq.symm).elim
  · obtain ⟨u,v,m,l,r,hdr,b,c,d,eq,head,cp,hl,hr,_,_,ln,mem,left,right,out,keep,kl,kr⟩ := e
    obtain ⟨eu,ev,em⟩ := halfUnique eq
    subst u
    subst v
    subst m
    have hh : hdr = H := BitVec.eq_of_toNat_eq (head.trans tag.symm)
    subst hdr
    rw [copyDegrees cp] at out
    have meta := (keep 48 (by decide)).trans (out.links.trans (congrFun mem _))
    refine ⟨l,r,hl,hr,⟨c,?_,?_,keep.root.trans out.root,keep.mark.trans out.mark⟩,linkedReads ln meta⟩
    · rw [left,copyLoad mem,kl.root,quarterAddr]
      <;> rfl
    · rw [right,copyLoad mem,kr.root,quarterAddr]
      <;> rfl

#print axioms linkedReads
#print axioms copyLoad
#print axioms History.halfRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
