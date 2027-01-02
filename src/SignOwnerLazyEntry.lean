import SignOwnerLazyRow

/-! Parent joins and child returns at all three owner sites. A saved
cursor resumes at the next untested partner. A fresh seek descends
without loading a record. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {j n k i r : Nat}

def openAt (s : MachineState) (j : Nat) :=
  j = 1 ∨ (word s (framePtr j) 4).ult (word s (framePtr j) 8) = true

def tests (j : Nat) := if j = 1 then 1 else 6

structure AtRow (h : Height) (s t : MachineState) (j n k : Nat) : Prop extends Kept s t where
  pc : t.pc = loc h.seek 24
  ptr : t.getReg .x4 = framePtr j
  draw : t.getReg .x9 = framePtr (source j n)
  other : t.getReg .x8 = framePtr (peer j n)
  step : t.getReg .x13 = atByte n
  side : t.getReg .x14 = atByte (n%2)
  cursor : t.getReg .x16 = partner s j n k

private theorem Parent.test (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j) :
    ∃ t, Steps image s (tests j) (tests j) t ∧ t.pc = loc h.seek 6 ∧
      t.getReg .x4 = framePtr j ∧ Kept s t := by
  obtain ⟨t,run,next,pos,keep⟩ := h.site.seek pc (by rw [ptr]; exact a.span)
  by_cases top : j = 1
  · have yes : TopSeek.root s = true := by rw [TopSeek.root,ptr,a.root,top]; rfl
    rw [seekCost,yes,if_pos rfl] at run
    rw [OwnerSeek.seekPC,yes,if_pos rfl] at next
    rw [tests,if_pos top]
    exact ⟨_,run,next,pos.trans ptr,keep⟩
  · have lo := a.low
    have hi := a.high
    have no : TopSeek.root s = false := by
      rw [TopSeek.root,ptr,a.root]
      exact beq_eq_false_iff_ne.mpr (frame_ne (by omega) (by omega))
    have valid : full s = false := by rw [full,field,field,ptr,room.resolve_left top]; rfl
    have inner : TopSeek.tip s = false := by
      rw [TopSeek.tip,field,ptr,a.left]
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have size := frame_nat (j := 2*j) (by omega)
      rw [eq,show (0:Word).toNat = 0 from rfl] at size
      omega
    simp only [seekCost,OwnerSeek.seekPC,no,valid,inner,Bool.false_eq_true,if_false] at run next
    rw [tests,if_neg top]
    exact ⟨_,run,next,pos.trans ptr,keep⟩

private theorem Parent.join (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j) :
    ∃ t, Steps image s (tests j + joinCost s) (tests j + joinCost s) t ∧
      t.pc = loc h.seek (joinPC s) ∧ Kept s t ∧
      t.getReg .x4 = (if TopSeek.live s then framePtr j else framePtr (source j n)) ∧
      t.getReg .x9 = framePtr (source j n) ∧ t.getReg .x8 = framePtr (peer j n) ∧
      t.getReg .x13 = atByte n ∧ t.getReg .x14 = atByte (n%2) ∧
      t.getReg .x16 = word s (framePtr j) 28 := by
  obtain ⟨u,run,next,pos,keep⟩ := a.test pc ptr room
  obtain ⟨t,steps,here,parts⟩ := h.site.shared.join next (by rw [pos]; exact a.span)
  have fields (d : Nat) : field u d = word s (framePtr j) d := by
    rw [field,pos,word,MachineState.getMem,keep.mem]; rfl
  have cur : TopSeek.live u = TopSeek.live s := by rw [TopSeek.live,fields,TopSeek.live,field,ptr]
  have mode : batch u = batch s := by rw [batch,keep.regs _ (by decide)]; rfl
  have lazy : batch s = false := by rw [batch,a.pass]; rfl
  have dr : TopSeek.draw u = framePtr (source j n) := by
    rw [TopSeek.draw,fields,fields,a.left,a.index,a.select.1]
  have other : TopSeek.other u = framePtr (peer j n) := by
    rw [TopSeek.other,fields,fields,a.left,a.index,a.select.2]
  rw [joinCost,cur,mode] at steps
  rw [joinPC,cur,mode] at here
  refine ⟨_,run.trans steps,here,keep.trans parts.toKept,?_,parts.drawn.trans dr,
    parts.partner.trans other,?_,?_,parts.cursor.trans (fields _)⟩
  · rw [parts.frame,cur,mode,lazy,Bool.or_false,pos,dr]
  · rw [parts.step,fields,a.index]
  · rw [parts.bit,fields,a.index,a.bit]

theorem Parent.descend (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (fresh : word s (framePtr j) 28 = 0) :
    ∃ t, Steps image s (tests j+12) (tests j+12) t ∧ t.pc = h.seek ∧
      t.getReg .x4 = framePtr (source j n) ∧ Kept s t := by
  obtain ⟨t,run,next,keep,node,_⟩ := a.join pc ptr room
  have cur : TopSeek.live s = false := by rw [TopSeek.live,field,ptr,fresh]; rfl
  have lazy : batch s = false := by rw [batch,a.pass]; rfl
  simp only [joinCost,joinPC,cur,lazy,Bool.false_eq_true,if_false] at run next node
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨_,run,next,node,keep⟩

theorem Parent.returning (a : Parent s j n) (pc : s.pc = loc h.seek 18)
    (child : s.getReg .x4 = framePtr (source j n))
    (link : word s (framePtr (source j n)) 20 = framePtr j) :
    ∃ t, Steps image s 6 6 t ∧ AtRow h s t j n 0 := by
  have par : field s 20 = framePtr j := by rw [field,child,link]
  have sib : s.getReg .x4 ^^^ 64 = framePtr (peer j n) := by rw [child,sibling a.high]
  obtain ⟨t,run,next,keep,parent,dr,other,step,bit,cur⟩ := h.site.shared.resume pc
    (by rw [child]; exact a.children.1) (by rw [par]; exact a.span)
    (by rw [sib]; exact a.children.2)
  rw [par,a.index] at step bit
  rw [a.bit] at bit
  refine ⟨_,run,keep,next,parent.trans par,dr.trans child,other.trans sib,step,bit,?_⟩
  rw [cur,sib,partner,record,show atByte (32*0) = 0#64 from rfl,BitVec.add_zero]

theorem Row.pending (a : Row s j n k) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (saved : word s (framePtr j) 28 = partner s j n k) :
    ∃ t, Steps image s (tests j+9) (tests j+9) t ∧ AtRow h s t j n k := by
  obtain ⟨t,run,next,keep,node,dr,other,step,bit,cur⟩ := a.toParent.join pc ptr room
  have pending : TopSeek.live s = true := by
    rw [TopSeek.live,field,ptr,saved]
    apply bne_iff_ne.mpr
    intro eq
    have := (a.cursor a.seen).1
    rw [eq] at this
    exact absurd this (by decide)
  rw [joinCost,pending,if_pos rfl] at run
  rw [joinPC,pending,if_pos rfl] at next
  rw [pending,if_pos rfl] at node
  exact ⟨_,run,keep,next,node,dr,other,step,bit,cur.trans saved⟩

/-- The nonroot capacity check runs before any cursor is examined. -/
theorem full_seek (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j)
    (ref : s.getReg .x6 = 0x101040) (lo : 1 < j) (hi : j < 128)
    (limit : (word s (framePtr j) 8).toNat ≤ (word s (framePtr j) 4).toNat) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = loc h.seek 150 ∧
      t.getReg .x4 = framePtr j ∧ Kept s t := by
  obtain ⟨t,run,next,pos,keep⟩ := h.site.seek pc (by rw [ptr]; exact frame_span hi)
  have no : TopSeek.root s = false := by
    rw [TopSeek.root,ptr,ref]
    exact beq_eq_false_iff_ne.mpr (frame_ne lo hi)
  have stop : full s = true := by
    simp [full,field,ptr,BitVec.ult,limit]
  simp only [seekCost,OwnerSeek.seekPC,no,stop,Bool.false_eq_true,if_false,if_true] at run next
  exact ⟨_,run,next,pos.trans ptr,keep⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
