import SignOwnerAllRows
import SignOwnerNextSeek

/-! Static fields read on the next draw. The first two list ends
may change, while the limit of the first list and the entire
sibling subtree survive both menu calls. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek (word)
variable {s t u : MachineState} {h : Height} {q : Hash}

def Height.thirdFrame (h : Height) := h.firstFrame+128
def Height.thirdPtr (h : Height) := atByte h.thirdFrame
def Height.thirdList (h : Height) := h.secondList + (h.secondList - h.firstList)

structure Waiting (h : Height) (s : MachineState) : Prop where
  space : (atByte (h.firstList+32)).ult (word s (atByte h.firstFrame) 8) = true
  tip : word s (atByte h.firstFrame) 16 = 0
  owner : word s (atByte h.firstFrame) 40 = 0
  parent : word s (atByte h.firstFrame) 20 = h.parentPtr
  right : (word s (h.parentPtr+64) 4).ult (word s (h.parentPtr+64) 8) = true
  child : word s (h.parentPtr+64) 16 = h.thirdPtr
  fresh : s.getMem (h.parentPtr+64+24) = 0
  room : (word s h.thirdPtr 4).ult (word s h.thirdPtr 8) = true
  leaf : word s h.thirdPtr 16 = 0
  number : word s h.thirdPtr 40 = 2
  link : word s h.thirdPtr 20 = h.parentPtr+64
  start : word s h.thirdPtr 0 = atByte h.thirdList
  finish : word s h.thirdPtr 4 = atByte h.thirdList

private theorem nodeRoom {i : Nat} {leaf : Bool} {a b o : Word} (f : Node i leaf a b o s)
    (room : (extend a).ult (extend (a+b)) = true) :
    (word s (framePtr i) 4).ult (word s (framePtr i) 8) = true := by
  have x : word s (framePtr i) 4 = extend a := congrArg (BitVec.zeroExtend 64) f.finish
  have y : word s (framePtr i) 8 = extend (a+b) := congrArg (BitVec.zeroExtend 64) f.limit
  rw [x,y]; exact room

private theorem assembleWaiting {i j k : Nat} {a b c d e : Word}
    (x : Node i true a b 0 s) (y : Node j false c d 0 s) (z : Node k true e b 2 s)
    (i0 : atByte h.firstFrame = framePtr i) (i1 : h.parentPtr+64 = framePtr j)
    (i2 : h.thirdPtr = framePtr k)
    (room : (atByte (h.firstList+32)).ult (extend (a+b)) = true)
    (link : extend (parentPtr i) = h.parentPtr)
    (usable : (extend c).ult (extend (c+d)) = true)
    (child : extend (child j false) = h.thirdPtr)
    (last : (extend e).ult (extend (e+b)) = true)
    (back : extend (parentPtr k) = h.parentPtr+64)
    (list : extend e = atByte h.thirdList) :
    Waiting h s := by
  constructor
  · have limit : word s (framePtr i) 8 = extend (a+b) := congrArg (BitVec.zeroExtend 64) x.limit
    rw [i0,limit]; exact room
  · rw [i0]; exact congrArg (BitVec.zeroExtend 64) x.left
  · rw [i0]; exact congrArg (BitVec.zeroExtend 64) (x.number rfl)
  · rw [i0]; exact (congrArg (BitVec.zeroExtend 64) x.link).trans link
  · rw [i1]; exact nodeRoom y usable
  · rw [i1]; exact (congrArg (BitVec.zeroExtend 64) y.left).trans child
  · rw [i1]; exact y.step
  · rw [i2]; exact nodeRoom z last
  · rw [i2]; exact congrArg (BitVec.zeroExtend 64) z.left
  · rw [i2]; exact congrArg (BitVec.zeroExtend 64) (z.number rfl)
  · rw [i2]; exact (congrArg (BitVec.zeroExtend 64) z.link).trans back
  · rw [i2]; exact (congrArg (BitVec.zeroExtend 64) z.start).trans list
  · rw [i2]; exact (congrArg (BitVec.zeroExtend 64) z.finish).trans list

theorem Installed.waiting (inst : Installed h s) : Waiting h s := by
  have rows := inst.nodes
  cases h <;> simp only [capacity,List.cons_append,List.nil_append,Nodes] at rows
  · exact assembleWaiting (rows.2.2.2.2.1 0 (by decide)) (rows.2.2.2.1 1 (by decide))
      (rows.2.2.2.2.1 2 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact assembleWaiting (rows.2.2.2.2.2.1 0 (by decide)) (rows.2.2.2.2.1 1 (by decide))
      (rows.2.2.2.2.2.1 2 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact assembleWaiting (rows.2.2.2.2.2.2.1 0 (by decide)) (rows.2.2.2.2.2.1 1 (by decide))
      (rows.2.2.2.2.2.2.1 2 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Later (h : Height) (x : Word) :=
  h.parentPtr.toNat < x.toNat ∧ x.toNat < 0x103000 ∧ x.toNat ≠ h.firstFrame ∧
    x.toNat ≠ h.secondFrame ∧ x ≠ h.parentPtr+24

theorem Waiting.keep (a : Waiting h s)
    (mem : ∀ x, Later h x → t.getMem x = s.getMem x) : Waiting h t := by
  constructor
  all_goals
    try unfold word
    repeat' rw [mem _ (by cases h <;> unfold Later <;> decide)]
  · exact a.space
  · exact a.tip
  · exact a.owner
  · exact a.parent
  · exact a.right
  · exact a.child
  · exact a.fresh
  · exact a.room
  · exact a.leaf
  · exact a.number
  · exact a.link
  · exact a.start
  · exact a.finish

theorem Waiting.menu {p : Word} {f b : Nat} (a : Waiting h s)
    (entry : OwnerMenu.Entry s p f b 0) (out : OwnerMenu.Result q s u t p f b 0)
    (which : f = h.firstFrame ∨ f = h.secondFrame) : Waiting h t := by
  apply a.keep
  rintro x ⟨lo,hi,ne,ne',_⟩
  have bound : 0x101000 ≤ h.parentPtr.toNat := by cases h <;> decide
  have start := entry.list_lo
  exact out.frame x (entry.outside x (by omega)) (by omega) (.inl (by omega)) (fun i eq => by cases eq)

end Alias29.U2752.Signer.Scan.Stores.Owner
