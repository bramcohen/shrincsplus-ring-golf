import ReaderMenuSerial2752
import ReaderOwnerHalfRead2752

/-! See ReaderMenuSerial2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Verifier (Forward Unary RingWalk)
open Forward (seed route direction)
open Signer.MenuChain (load Triple pairTag)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {q : Hash} {A : Accepted} {D : RingWalk.Inputs} {s : MachineState}
  {ptr : Word} {B n j d : ℕ} {X Y : Triple}

def tipNode (s : MachineState) (ptr : Word) := nodeOf (load s ptr)

theorem Loaded.parentAt (f : Loaded q D.header B d n s ptr X Y)
    (small : j < 2) (base : RingWalk.ownBase A j = BitVec.ofNat 64 B)
    (tag : RingWalk.serial A D j = pairTag B n) :
    RingWalk.parent q A D j (nodeOf X,nodeOf Y) = tipNode s ptr := by
  obtain ⟨c,l,r,root,_⟩ := f
  have step := specEnd q D.header B d c n
  dsimp only at step
  rw [l,r] at step
  simp only [RingWalk.parent,RingWalk.request,base,tag,menuCap small,tipNode,root]
  exact step

theorem Loaded.siblingAt (f : Loaded q D.header B d n s ptr X Y)
    (small : j < 2) (base : RingWalk.otherBase A j = BitVec.ofNat 64 B)
    (degree : d = Forward.value A j)
    (mark : D.mark j = nodeOf (load s (ptr+24))) :
    Unary.ordinary q D.header (RingWalk.otherBase A j) (Forward.value A j) (D.mark j) =
      tipNode s ptr := by
  obtain ⟨c,_,_,root,saved⟩ := f
  rw [tipNode,base,mark,saved,root,← degree]
  exact specSaved q D.header B d c n (degree.trans_le (menuDigit A small))

def pickSide (A : Accepted) (j : ℕ) := decide (direction (route A) j = 1)

theorem sideValue (A : Accepted) (j : ℕ) :
    (pickSide A j).toNat = direction (route A) j ∧
    (!pickSide A j).toNat = 1 - direction (route A) j := by
  have b := Forward.direction_lt (route A) j
  have e : direction (route A) j = 0 ∨ direction (route A) j = 1 := by omega
  unfold pickSide
  rcases e with h|h <;> rw [h] <;> decide

theorem orderAt {v : Unary.Node} (P : Bool → Word)
    (own : v = tipNode s (P (pickSide A j)))
    (other : Unary.ordinary q D.header (RingWalk.otherBase A j) (Forward.value A j)
      (D.mark j) = tipNode s (P (!pickSide A j))) :
    RingWalk.ordered q A D j v = (tipNode s (P false),tipNode s (P true)) := by
  have b := Forward.direction_lt (route A) j
  have e : direction (route A) j = 0 ∨ direction (route A) j = 1 := by omega
  simp only [RingWalk.ordered,own,other,pickSide]
  rcases e with h|h <;> rw [h] <;> rfl

#print axioms tipNode
#print axioms Loaded.parentAt
#print axioms Loaded.siblingAt
#print axioms pickSide
#print axioms sideValue
#print axioms orderAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
