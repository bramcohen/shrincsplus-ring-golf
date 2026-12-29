import SignRouteTipParent

/-! Recover the first parent query from the two stored child pointers
at the next seek. The readback uses only the layer and the return state. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 250000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}

def storedLeft (l : Layer) (f : MachineState) : Word :=
  (extractWord32 (f.getMem (parentSlot l + 16)) 0).zeroExtend 64

def storedRight (l : Layer) (f : MachineState) : Word :=
  (extractWord32 (f.getMem (parentSlot l + 16)) 1).zeroExtend 64

def storedWords (l : Layer) (f : MachineState) : Nat → Word
  | 0 => parentHeader l
  | 1 => f.getMem 0x2008
  | 2 => f.getMem (storedLeft l f)
  | 3 => f.getMem (storedLeft l f + 8)
  | 4 => f.getMem (storedRight l f)
  | 5 => f.getMem (storedRight l f + 8)
  | _ => 0

private theorem widen {p : Word} (hi : p.toNat ≤ 0xfcf000) :
    (p.truncate 32).zeroExtend 64 = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

theorem ParentRecord.links {a : BitVec 256} (row : ParentRecord l f a) :
    storedLeft l f = headSlot l ∧ storedRight l f = rightSlot l := by
  unfold storedLeft storedRight
  rw [row.left,row.right]
  have hi := (right_span l).2.1
  exact ⟨widen (head_span l).2.1,widen (p := rightSlot l) (by omega)⟩

/-- Following the saved links reads the actual input, including the original
tree number and the order of the reduced child replies. -/
theorem Returned.follow_links (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) :
    storedWords l f = TopHash.pairWords m := by
  obtain ⟨left,right⟩ := (out.record a d).links
  obtain ⟨ll,rr⟩ := out.children a d
  rw [a.words d]
  funext j
  match j with
  | 0 => rfl
  | 1 => exact out.index a d
  | 2 => rw [storedWords,left]; exact ll.1
  | 3 => rw [storedWords,left]; exact ll.2.1
  | 4 => rw [storedWords,right]; exact rr.1
  | 5 => rw [storedWords,right]; exact rr.2.1
  | _+6 => rfl

/-- The live packet, the four raw reply words and the reduced record
all describe the same one-block call. -/
structure ParentRead (l : Layer) (h : Hash) (f : MachineState) : Prop where
  packet : ∀ j < 8, f.getMem (0x2000 + BitVec.ofNat 64 (8*j)) = storedWords l f j
  answer : TopHash.Answer f (h (TopHash.packet (storedWords l f)))
  record : ParentRecord l f (h (TopHash.packet (storedWords l f)))

private theorem of_words {input : Nat → Word} (eq : storedWords l f = input)
    (packet : ∀ j < 8, f.getMem (0x2000 + BitVec.ofNat 64 (8*j)) = input j)
    (answer : TopHash.Answer f (h (TopHash.packet input)))
    (record : ParentRecord l f (h (TopHash.packet input))) : ParentRead l h f := by
  subst input
  exact ⟨packet,answer,record⟩

theorem Returned.parent_read (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) :
    OwnerMatched.request m = TopHash.packet (storedWords l f) ∧ ParentRead l h f := by
  have eq := out.follow_links a d
  have words := a.words d
  exact ⟨congrArg TopHash.packet eq.symm, of_words (eq.trans words)
    (fun j hj => (out.receipt.request j hj).trans (congrFun words j))
    out.receipt.toAnswer (out.record a d)⟩

#print axioms ParentRecord.links
#print axioms Returned.follow_links
#print axioms Returned.parent_read
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
