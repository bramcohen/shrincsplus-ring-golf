import SignOwnerSibling

/-! The first two tips share a parent. The data used to resume after
the first call is disjoint from the dword holding its new list end. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek (word Span)
variable {h : Height} {s t : MachineState}

def Height.parentFrame : Height → Nat
  | .four => 0x101200 | .five => 0x101400 | .six => 0x101800

def Height.secondFrame (h : Height) := h.firstFrame + 64

def Height.secondList (h : Height) := h.firstList + 72 * match h with
  | .four => 616 | .five => 274 | .six => 211

def Height.parentPtr (h : Height) := atByte h.parentFrame
def Height.secondPtr (h : Height) := atByte h.secondFrame

structure Adjacent (h : Height) (s : MachineState) : Prop where
  leftParent : word s (atByte h.firstFrame) 20 = h.parentPtr
  rightParent : word s h.secondPtr 20 = h.parentPtr
  parentRoom : (word s h.parentPtr 4).ult (word s h.parentPtr 8) = true
  left : word s h.parentPtr 16 = atByte h.firstFrame
  room : (word s h.secondPtr 4).ult (word s h.secondPtr 8) = true
  leaf : word s h.secondPtr 16 = 0
  start : word s h.secondPtr 0 = atByte h.secondList
  finish : word s h.secondPtr 4 = atByte h.secondList
  owner : word s h.secondPtr 40 = 1

structure FreshPair (h : Height) (s : MachineState) : Prop extends Adjacent h s where
  step : s.getMem (h.parentPtr+24) = 0

private theorem frames {i j c : Nat} {a b d : Word}
    (f : Face i false a b 0 s) (r : Siblings j d c s)
    (parent : h.parentPtr = framePtr i) (first : atByte h.firstFrame = framePtr j)
    (second : h.secondPtr = framePtr (j+1))
    (lp : extend (parentPtr j) = framePtr i) (rp : extend (parentPtr (j+1)) = framePtr i)
    (nonempty : (extend a).ult (extend (a+b)) = true)
    (left : extend (child i false) = framePtr j)
    (list : extend (advance d (atByte (32*c)) (atByte (4*c))) = atByte h.secondList)
    (space : (atByte h.secondList).ult
      (extend (advance d (atByte (32*c)) (atByte (4*c)) + atByte (32*c))) = true) :
    FreshPair h s := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [first,parent]; exact (congrArg (BitVec.zeroExtend 64) r.left).trans lp
  · rw [second,parent]; exact (congrArg (BitVec.zeroExtend 64) r.right).trans rp
  · rw [parent]
    have x : word s (framePtr i) 4 = extend a := congrArg (BitVec.zeroExtend 64) f.finish
    have y : word s (framePtr i) 8 = extend (a+b) := congrArg (BitVec.zeroExtend 64) f.limit
    rw [x,y]; exact nonempty
  · rw [first,parent]; exact (congrArg (BitVec.zeroExtend 64) f.left).trans left
  · rw [second]
    have x : word s (framePtr (j+1)) 4 = atByte h.secondList :=
      (congrArg (BitVec.zeroExtend 64) r.frame.finish).trans list
    have y : word s (framePtr (j+1)) 8 =
        extend (advance d (atByte (32*c)) (atByte (4*c)) + atByte (32*c)) :=
      congrArg (BitVec.zeroExtend 64) r.frame.limit
    rw [x,y]; exact space
  · rw [second]; exact congrArg (BitVec.zeroExtend 64) r.frame.left
  · rw [second]; exact (congrArg (BitVec.zeroExtend 64) r.frame.start).trans list
  · rw [second]; exact (congrArg (BitVec.zeroExtend 64) r.frame.finish).trans list
  · rw [second]; exact congrArg (BitVec.zeroExtend 64) (r.frame.number rfl)
  · rw [parent]; exact f.step

theorem Installed.freshPair (e : Installed h s) : FreshPair h s := by
  have rows := e.firsts.2
  have pair := e.lastPair
  cases h <;> simp only [capacity,List.cons_append,
    List.nil_append,Firsts,LastPair] at rows pair
  · exact frames rows.2.2.2.1 pair rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact frames rows.2.2.2.2.1 pair rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact frames rows.2.2.2.2.2.1 pair rfl rfl rfl rfl rfl rfl rfl rfl rfl

def PairCell (h : Height) (x : Word) : Prop :=
  0x101000 ≤ x.toNat ∧ x.toNat < 0x103000 ∧ x.toNat ≠ h.firstFrame

theorem Adjacent.keep (a : Adjacent h s)
    (mem : ∀ x, PairCell h x → x ≠ h.parentPtr+24 → t.getMem x = s.getMem x) :
    Adjacent h t := by
  constructor
  all_goals
    unfold word
    repeat' rw [mem _ (by cases h <;> unfold PairCell <;> decide) (by cases h <;> decide)]
  · exact a.leftParent
  · exact a.rightParent
  · exact a.parentRoom
  · exact a.left
  · exact a.room
  · exact a.leaf
  · exact a.start
  · exact a.finish
  · exact a.owner

theorem FreshPair.keep (a : FreshPair h s)
    (mem : ∀ x, PairCell h x → t.getMem x = s.getMem x) : FreshPair h t :=
  ⟨a.toAdjacent.keep (fun x hx _ => mem x hx),
    (mem _ (by cases h <;> unfold PairCell <;> decide)).trans a.step⟩

theorem FreshPair.after_menu {u : MachineState} {q : Hash} (f : FreshPair h s)
    (e : OwnerMenu.Entry s h.tip h.firstFrame h.firstList 0)
    (r : OwnerMenu.Result q s u t h.tip h.firstFrame h.firstList 0) :
    FreshPair h t := by
  apply f.keep
  rintro x ⟨lo,hi,ne⟩
  have start := e.list_lo
  exact r.frame x (e.outside x (by omega)) ne (.inl (by omega))
    (fun i eq => by cases eq)

end Alias29.U2752.Signer.Scan.Stores.Owner
