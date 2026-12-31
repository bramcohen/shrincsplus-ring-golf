import SignLogCapChildRowHeld2752
import SignLogCapPairReload2752
import SignOwnerLazyScan

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension".
The row facts are those of SignOwnerLazyEntry, with the owner prefix
on the installed image. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (reloadParent enter selectChild)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def siteHeight : OwnerOffer.Tree → Height
  | .four => .four
  | .five => .five
  | .six => .six

theorem siteHeight_seek (l : OwnerOffer.Tree) : (siteHeight l).seek = l.seek := by
  cases l <;> rfl

variable {l : OwnerOffer.Tree} {s t u : MachineState} {j n k i r : Nat}

theorem Parent.returnLog (a : Parent s j n) (h : Hash) (pc : s.pc = loc l.seek 18)
    (child : s.getReg .x4 = framePtr (source j n))
    (link : word s (framePtr (source j n)) 20 = framePtr j) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 6 ∧ AtRow (siteHeight l) s t j n 0 := by
  have par : field s 20 = framePtr j := by rw [field,child,link]
  have sib : s.getReg .x4 ^^^ 64 = framePtr (peer j n) := by rw [child,sibling a.high]
  obtain ⟨t,run,next,keep,parent,dr,other,step,bit,cur⟩ := reloadParent pc
    (by rw [child]; exact a.children.1) (by rw [par]; exact a.span)
    (by rw [sib]; exact a.children.2)
  rw [par,a.index] at step bit
  rw [a.bit] at bit
  refine ⟨t,(run.sound h).1,keep,by rw [siteHeight_seek]; exact next,parent.trans par,
    dr.trans child,other.trans sib,step,bit,?_⟩
  rw [cur,sib,partner,record,show atByte (32*0) = 0#64 from rfl,BitVec.add_zero]

private theorem Parent.joinLog (a : Parent s j n) (h : Hash) (deep : 1 < j) (pc : s.pc = l.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j) :
    ∃ t, Prefix SignerLog.image h ownerStop s t (6 + joinCost s) ∧
      t.pc = loc l.seek (joinPC s) ∧ Kept s t ∧
      t.getReg .x4 = (if TopSeek.live s then framePtr j else framePtr (source j n)) ∧
      t.getReg .x9 = framePtr (source j n) ∧ t.getReg .x8 = framePtr (peer j n) ∧
      t.getReg .x13 = atByte n ∧ t.getReg .x14 = atByte (n%2) ∧
      t.getReg .x16 = word s (framePtr j) 28 := by
  have hi := a.high
  have no : TopSeek.root s = false := by
    rw [TopSeek.root,ptr,a.root]
    exact beq_eq_false_iff_ne.mpr (frame_ne deep (by omega))
  have valid : full s = false := by
    rw [full,field,field,ptr,room.resolve_left (by omega)]; rfl
  have inner : TopSeek.tip s = false := by
    rw [TopSeek.tip,field,ptr,a.left]
    apply beq_eq_false_iff_ne.mpr
    intro eq
    have size := frame_nat (j := 2*j) (by omega)
    rw [eq,show (0:Word).toNat = 0 from rfl] at size
    omega
  obtain ⟨u,run,next,pos,keep⟩ := enter pc (by rw [ptr]; exact a.span) no valid
  rw [inner,if_neg (by decide)] at next
  have pos := pos.trans ptr
  obtain ⟨t,steps,here,parts⟩ := selectChild next (by rw [pos]; exact a.span)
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
  refine ⟨_,(run.sound h).1.trans (steps.sound h).1,here,keep.trans parts.toKept,?_,parts.drawn.trans dr,
    parts.partner.trans other,?_,?_,parts.cursor.trans (fields _)⟩
  · rw [parts.frame,cur,mode,lazy,Bool.or_false,pos,dr]
  · rw [parts.step,fields,a.index]
  · rw [parts.bit,fields,a.index,a.bit]

theorem Parent.descendLog (a : Parent s j n) (h : Hash) (deep : 1 < j) (pc : s.pc = l.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (fresh : word s (framePtr j) 28 = 0) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 18 ∧ t.pc = l.seek ∧
      t.getReg .x4 = framePtr (source j n) ∧ Kept s t := by
  obtain ⟨t,run,next,keep,node,_⟩ := a.joinLog h deep pc ptr room
  have cur : TopSeek.live s = false := by rw [TopSeek.live,field,ptr,fresh]; rfl
  have lazy : batch s = false := by rw [batch,a.pass]; rfl
  simp only [joinCost,joinPC,cur,lazy,Bool.false_eq_true,if_false] at run next node
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨_,run,next,node,keep⟩

theorem Row.pendingLog (a : Row s j n k) (h : Hash) (deep : 1 < j) (pc : s.pc = l.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (saved : word s (framePtr j) 28 = partner s j n k) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 15 ∧ AtRow (siteHeight l) s t j n k := by
  obtain ⟨t,run,next,keep,node,dr,other,step,bit,cur⟩ := a.toParent.joinLog h deep pc ptr room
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
  exact ⟨_,run,keep,by rw [siteHeight_seek]; exact next,node,dr,other,step,bit,cur.trans saved⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
