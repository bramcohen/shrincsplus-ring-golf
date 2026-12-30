import SignLogCapChildRange2752
import SignLogCapPairPartner2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow.OwnerPair (found exhausted_range)
open TopSeek (loc Span current limit label stateAddr incWord)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {l : Tree} {s t u : MachineState} {n : Nat}

structure RowWrite (s t : MachineState) (w : Word) : Prop where
  regs : RegsPreserved (.x1 :: TopSeek.scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  stored : t.getMem (stateAddr s) = w
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

theorem ToPartners.write {w : Word} (a : ToPartners s u) (b : TopSeek.Write u t w) :
    RowWrite s t w := by
  have addr : stateAddr u = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (by decide),b.frame.trans a.frame,
    addr ▸ b.stored,?_⟩
  intro p hp
  rw [b.keep _ (by rw [addr]; exact hp),MachineState.getMem,a.mem]
  rfl

def Available (s : MachineState) (j : Nat) :=
  (TopSeek.slot s j).ult (limit s) = true ∧ Span (TopSeek.slot s j) 32

def Bypassed (s : MachineState) (n : Nat) :=
  ∀ j < n, Available s j ∧ label s (current s) ≠ label s (TopSeek.slot s j)

theorem ToPartners.same (a : ToPartners s u) (j : Nat) : TopSeek.slot u j = TopSeek.slot s j := by
  rw [TopSeek.slot,a.cursor]; rfl

theorem ToPartners.present (a : ToPartners s u) (p : Available s n) : TopSeek.Present u n := by
  rw [TopSeek.Present,a.same,a.stop]; exact p

theorem ToPartners.atLabel (a : ToPartners s u) (j : Nat) :
    label u (TopSeek.slot u j) = label s (TopSeek.slot s j) := by
  rw [a.same,label,TopSeek.word,MachineState.getMem,a.mem]
  rfl

theorem ToPartners.skipped (a : ToPartners s u) (p : Bypassed s n) : TopSeek.Skipped u n := by
  intro j hj
  refine ⟨a.present (p j hj).1,?_⟩
  rw [a.tag,a.atLabel]
  exact (p j hj).2

structure RowStart (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = loc l.seek 24
  mode : s.getReg .x7 = 0
  deep : s.getReg .x4 ≠ s.getReg .x6
  partner : Span (s.getReg .x8) 64
  drawn : Span (s.getReg .x9) 64
  active : Span (current s) 32
  frame : Span (s.getReg .x4) 64

theorem RowStart.hit (r : RowStart l s) (h : Hash) (no : Bypassed s n) (p : Available s n)
    (eq : label s (current s) = label s (TopSeek.slot s n)) :
    ∃ t, Prefix image h ownerStop s t (4*n+22) ∧ t.pc = loc l.seek 90 ∧
      RowWrite s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((TopSeek.slot s n+32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then TopSeek.slot s n else current s) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then current s else TopSeek.slot s n) := by
  obtain ⟨u,pre,pc,a⟩ := toPartners h r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,left,right⟩ := found pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (a.present p) (by rw [a.tag,a.atLabel]; exact eq)
  have write := a.write out
  rw [stateAddr,a.frame,MachineState.getMem,a.mem,a.same] at write
  rw [a.side,a.same,a.draw] at left right
  rw [show 4*n+22 = 13+(4*n+9) by omega]
  exact ⟨t,pre.trans (path.sound h).1,next,write,left,right⟩

theorem RowStart.miss (r : RowStart l s) (h : Hash) (no : Bypassed s n)
    (stop : (TopSeek.slot s n).ult (limit s) = false) :
    ∃ t, Prefix image h ownerStop s t (4*n+18) ∧ t.pc = l.seek ∧ RowWrite s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u,pre,pc,a⟩ := toPartners h r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,inc⟩ := exhausted_range pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (by rw [a.same,a.stop]; exact stop)
  have write := a.write out
  rw [incWord,stateAddr,a.frame,a.step,MachineState.getMem,a.mem] at write
  rw [a.step] at inc
  rw [show 4*n+18 = 13+(4*n+5) by omega]
  exact ⟨t,pre.trans (path.sound h).1,next,write,inc⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
