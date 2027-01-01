import SignLogSeekRootRows2752

/-!
The root row on the log image, machine side: seek word 24 with the root frame active (x4 = x6) to
the seek word (advance) or to the matched word (a pair from the bucket chain).

Path: the range (9 steps) to word 38, the call of the indexed scan helper, `LogHeads.Scan.scan`
(at most 13 steps), then `pair44` (4 steps) or `adv51` (4 steps), at most 27 steps in all.

* `rootLabel s`: the tag of the drawn record (`current s + 24`). `rootSaved s`: CUR, the word at
  `x4 + 28`. `rootSlot s`: the bucket head cell `limit(x8) + 4·label` of the partner child if CUR
  is zero, else CUR. These are the helper's `label`, `saved`, `selected` read at word 24.
* `RootIn l s xs d`: word 24, lazy, at the root, the three frame spans and the drawn record span,
  CUR and (when CUR is zero) the partner limit readable, and `Chain s (rootSlot s) xs d`, the
  bucket chain from the selected slot.
* `root_plain`: an empty chain gives the seek word with STEP advanced (`incWord`); a chain
  `p :: _` gives the matched word with CUR := `p + 28` (as a 32-bit word at `x4 + 28`) and
  x17/x18 the drawn record and `p` ordered by the side bit.

What the chain and CUR mean for the logical heap (the root cursor clause) is not stated here.
No hypotheses beyond the lemma's own.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose seekPC)
open TopSeek (Span Kept loc current clipped stateAddr incWord rowCost rowPC)
open LogHeads.Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

variable {l : Layer} {s : MachineState} {xs : List Word} {d : Word}

def rootLabel (s : MachineState) : Word := pointer s (current s + 24)
def rootSaved (s : MachineState) : Word := pointer s (s.getReg .x4 + 28)
def rootSlot (s : MachineState) : Word :=
  if rootSaved s = 0 then pointer s (s.getReg .x8 + 8) + (rootLabel s <<< (2 : Nat)) else rootSaved s

structure RootIn (l : Layer) (s : MachineState) (xs : List Word) (d : Word) : Prop where
  pc : s.pc = loc (seekPC l) 24
  lazy : s.getReg .x7 = 0
  root : s.getReg .x4 = s.getReg .x6
  frame : Span (s.getReg .x4) 64
  partner : Span (s.getReg .x8) 64
  drawn : Span (s.getReg .x9) 64
  cur : Span (current s) 32
  saved : accessValid (s.getReg .x4 + 28) 4 = true
  limit : rootSaved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true
  chain : Chain s (rootSlot s) xs d

/-- The end of a root row. -/
def RootOut (l : Layer) (s t : MachineState) (xs : List Word) : Prop :=
  RegsPreserved (.x1 :: TopSeek.scratch) s t ∧ t.getReg .x4 = s.getReg .x4 ∧
  ((xs = [] ∧ t.pc = seekPC l ∧ t.getMem (stateAddr s) = incWord s ∧
      ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a) ∨
   ∃ p rest, xs = p :: rest ∧ t.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)) ∧
     t.mem = (s.setWord32 (s.getReg .x4 + 28) ((p + 28).truncate 32)).mem ∧
     t.getReg .x17 = (if s.getReg .x14 != 0 then p else current s) ∧
     t.getReg .x18 = (if s.getReg .x14 != 0 then current s else p))

theorem root_plain (d0 : RootIn l s xs d) :
    ∃ t k, Plain l s t k ∧ k ≤ 27 ∧ RootOut l s t xs := by
  obtain ⟨v,run1,pc1,r⟩ := (LogHeap.Seek.shared l).range d0.pc d0.partner d0.drawn
  have bt : TopSeek.batch s = false := by simp [TopSeek.batch,d0.lazy]
  have rc : rowCost s = 9 := by simp [rowCost,bt]
  have rp : rowPC s = 38 := by simp [rowPC,bt]
  rw [rc] at run1
  rw [rp] at pc1
  have run2 := block_scan pc1
  have p12 := seek_plain (run1.trans run2)
  let w := LogHeads.scanning l v
  have wmem : w.mem = s.mem := r.mem
  have wreg (x : Reg) (h1 : x ≠ .x1) : w.getReg x = v.getReg x := by
    simp only [w,LogHeads.scanning,MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ h1.symm]
  have w4 : w.getReg .x4 = s.getReg .x4 := (wreg .x4 (by decide)).trans r.frame
  have w6 : w.getReg .x6 = s.getReg .x6 := (wreg .x6 (by decide)).trans (r.regs .x6 (by decide))
  have w8 : w.getReg .x8 = s.getReg .x8 := (wreg .x8 (by decide)).trans r.other
  have w20 : w.getReg .x20 = current s := (wreg .x20 (by decide)).trans r.drawPtr
  have ptr (a : Word) : pointer w a = pointer s a := by
    simp only [pointer,WordMem.getWord32_eq,MachineState.getMem,wmem]
  have lab : LogHeads.Scan.label w = rootLabel s := by
    rw [LogHeads.Scan.label,w20,ptr]; rfl
  have sav : LogHeads.Scan.saved w = rootSaved s := by
    rw [LogHeads.Scan.saved,LogHeads.Scan.cur,w4,ptr]; rfl
  have sel : LogHeads.Scan.selected w = rootSlot s := by
    rw [LogHeads.Scan.selected,LogHeads.Scan.firstSlot,sav,lab,w8,ptr]; rfl
  have ready : LogHeads.Scan.Ready w := by
    refine ⟨rfl,?_,by rw [w4,w6]; exact d0.root,?_,?_⟩
    · rw [w20]; exact d0.cur.load 24 (by decide) (by decide)
    · rw [LogHeads.Scan.cur,w4]; exact d0.saved
    · intro z; rw [w8]; exact d0.limit (sav ▸ z)
  have chain : Chain w (LogHeads.Scan.selected w) xs d := by
    rw [sel]; exact d0.chain.keep wmem
  have site : CodeAt (SignerLog.Scan.PathWindow.slice 0x3c18 LogHeads.Scan.scanWords) 0x3c18
      LogHeads.Scan.scanWords :=
    SignerLog.Scan.PathWindow.slice_at (by decide) (by decide) (by decide)
  obtain ⟨u,k3,run3,hk3,res⟩ := LogHeads.Scan.scan site ready chain
  have clear : ∀ a : MachineState, (0x3c18 : Word).toNat ≤ a.pc.toNat →
      a.pc.toNat < (0x3c18 : Word).toNat + 4 * LogHeads.Scan.scanWords.length →
      ¬ SignerLog.Scan.TargetStages.stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have p3' := SignerLog.Scan.PathWindow.slice_run LogHeads.Scan.scanSite clear run3
  have p3 : Plain l w u k3 := ⟨p3'.1,p3'.2⟩
  have ureg (x : Reg) (hx : x ∉ (.x1 :: TopSeek.scratch)) : u.getReg x = s.getReg x := by
    rw [res.regs x (fun m => hx (by
      simp only [LogHeads.Scan.scratch,List.mem_cons,List.mem_nil_iff,or_false] at m
      rcases m with rfl|rfl|rfl <;> decide))]
    rw [wreg x (by rintro rfl; exact hx (by decide))]
    exact r.regs x (fun m => hx (List.mem_cons_of_mem _ m))
  have usc (x : Reg) (hx : x ∉ LogHeads.Scan.scratch) (h1 : x ≠ .x1) :
      u.getReg x = w.getReg x := res.regs x hx
  have u4 : u.getReg .x4 = s.getReg .x4 := (usc .x4 (by decide) (by decide)).trans w4
  have u13 : u.getReg .x13 = s.getReg .x13 :=
    (usc .x13 (by decide) (by decide)).trans ((wreg .x13 (by decide)).trans r.step)
  have u14 : u.getReg .x14 = s.getReg .x14 :=
    (usc .x14 (by decide) (by decide)).trans ((wreg .x14 (by decide)).trans r.side)
  have u20 : u.getReg .x20 = current s := (usc .x20 (by decide) (by decide)).trans w20
  have x1w : w.getReg .x1 = LogHeads.scanPC l + 4 := by
    simp only [w,LogHeads.scanning,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (show Reg.x1 ≠ Reg.x0 by decide)]
  rcases xs with _ | ⟨p,rest⟩
  · obtain ⟨upc,umem⟩ := LogHeads.Scan.exhausted chain res
    have upc' : u.pc = LogHeads.advancePC l := by
      rw [upc,x1w]; cases l <;> decide
    obtain ⟨t,run4,tpc,W,_⟩ := Seek.adv51 upc' (by rw [u4]; exact d0.frame)
    have p4 := seek_plain run4
    have sa : stateAddr u = stateAddr s := by rw [stateAddr,stateAddr,u4]
    have um : u.mem = s.mem := umem.trans wmem
    refine ⟨t,9 + 1 + (k3 + 4),p12.trans (p3.trans p4),by omega,
      fun x hx => (W.regs x (fun m => hx (List.mem_cons_of_mem _ m))).trans (ureg x hx),
      W.frame.trans u4,.inl ⟨rfl,tpc,?_,fun a ne => ?_⟩⟩
    · rw [← sa,W.stored,incWord,incWord,stateAddr,stateAddr,u4,u13,MachineState.getMem,
        MachineState.getMem,um]
    · rw [W.keep a (by rw [sa]; exact ne),MachineState.getMem,um]; rfl
  · obtain ⟨upc,u16,umem,_⟩ := LogHeads.Scan.found chain res
    have upc' : u.pc = loc (seekPC l) 44 := by
      rw [upc,x1w,← Seek.pairPC_eq]; cases l <;> decide
    obtain ⟨t,run4,tpc,kt,t4,x17,x18⟩ := Seek.pair44 upc'
    have p4 := seek_plain run4
    have back : p + 32 - 32 = p := BitVec.add_sub_cancel _ _
    refine ⟨t,9 + 1 + (k3 + 4),p12.trans (p3.trans p4),by omega,
      fun x hx => ?_,t4.trans u4,.inr ⟨p,rest,rfl,tpc,?_,?_,?_⟩⟩
    · rw [kt.regs x (fun m => hx (List.mem_cons_of_mem _ m))]; exact ureg x hx
    · rw [kt.mem,umem]
      simp only [MachineState.setWord32,MachineState.setMem,MachineState.getMem,LogHeads.Scan.cur,
        w4,wmem]
    · rw [x17,u14,u16,back,u20]
    · rw [x18,u14,u16,back,u20]

end Alias29.U2752.LogHeap.Logical
