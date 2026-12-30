import SignLogCapChildSuccessor2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Lower (children)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem afterItem (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) (k : Nat) :
    (Site.owner l).itemPtr w b k = (Site.owner l).itemPtr s b k := by
  rw [← ins.item pool cell call.node k]
  unfold itemPtr TopSeek.first
  rw [out.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide)
    (by cases l <;> cases b <;> decide)]

theorem afterCount (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) :
    Append.pointer w ((Site.owner l).childFrame b + 4) = (Site.owner l).itemPtr w b (j+1) := by
  rw [afterEnd call pool ins out,afterItem call pool cell ins out,call.address,
    itemPtr,itemPtr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
