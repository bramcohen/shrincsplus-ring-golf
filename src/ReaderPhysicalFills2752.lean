import ReaderPhysicalReplay2752

/-! ReaderPhysicalReplay2752.md, fills named by the retained machine links. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (row degree serial parent)
open Signer.MenuChain (load)
open Uniform2752.Digest (Place)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L : Finset (Slot h)} {s a : MachineState}
  {q : Hash} {p : Place} {o : Fin h.count} {i j : Fin 2} {k : Fin 25}
  {l : Fin 5} {H : Word}

def quarterFill (a : MachineState) (H : Word) (o : Nat) (i j : Fin 2) (l : Fin 5) : Fill :=
  let P := row o i.val j.val
  ⟨H,serial o i.val j.val,l.val,load a P,load a (P+32)⟩

def halfFill (s : MachineState) (H : Word) (o : Nat) (i : Fin 2) (ptr : Word) : Fill :=
  ⟨H,parent o i.val,0,load s (Row.quarter.child s ptr false),
    load s (Row.quarter.child s ptr true)⟩

theorem History.quarterStored (hist : History q p a L s) (tag : Chain.Header p H)
    (mem : quarterSlot o i j l ∈ L) :
    let ptr := addrOf (quarterSlot o i j l)
    let f := quarterFill a H o.val i j l
    load s ptr = f.node q 0 ∧ load s (ptr+24) = f.node q (degree a 1) ∧
      (s.getWord32 (ptr+48)).toNat = l.val := by
  obtain ⟨reads,nonce⟩ := hist.quarterRead tag mem
  have e := Fill.stored q (degree a 1) (quarterFill a H o.val i j l) reads
  exact ⟨e.1,e.2,nonce⟩

theorem History.halfStored (hist : History q p a L s) (tag : Chain.Header p H)
    (mem : halfSlot o i k ∈ L) :
    let ptr := addrOf (halfSlot o i k)
    let f := halfFill s H o.val i ptr
    load s ptr = f.node q 0 ∧ load s (ptr+24) = f.node q (degree a 0) ∧
      ∃ l r : Fin 5, quarterSlot o i 0 l ∈ L ∧ quarterSlot o i 1 r ∈ L ∧
        Row.quarter.child s ptr false = addrOf (quarterSlot o i 0 l) ∧
        Row.quarter.child s ptr true = addrOf (quarterSlot o i 1 r) ∧
        f.left = (quarterFill a H o.val i 0 l).node q 0 ∧
        f.right = (quarterFill a H o.val i 1 r).node q 0 := by
  obtain ⟨l,r,ml,mr,reads,left,right⟩ := hist.halfRead tag mem
  let ptr := addrOf (halfSlot o i k)
  let f := halfFill s H o.val i ptr
  have first : f.left = load s (addrOf (quarterSlot o i 0 l)) := congrArg (load s) left
  have second : f.right = load s (addrOf (quarterSlot o i 1 r)) := congrArg (load s) right
  have seen : Loaded q f.header f.base (degree a 0) f.nonce s ptr f.left f.right := by
    rw [first,second]
    exact reads
  have e := Fill.stored q (degree a 0) f seen
  exact ⟨e.1,e.2,l,r,ml,mr,left,right,first.trans (hist.quarterStored tag ml).1,
    second.trans (hist.quarterStored tag mr).1⟩

#print axioms History.quarterStored
#print axioms History.halfStored
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
