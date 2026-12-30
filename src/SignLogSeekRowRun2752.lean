import SignLogSeekWindowRows2752
import SignLogHeapRuleSeek2752
import SignLogWalk2752

/-!
A nonroot row of the seek window on the log image, from seek word 24 to the seek word or to the
matched word (cost plan H4, machine side).

* `block_matched`: the matched branch (words 43 to 50) on the window slice, transferred from
  `LowerSeek.Site.matched`.
* `block_scan`: word 38 calls the shared scan helper; `deeper_plain`: below the root the helper
  reads the drawn label into x21 and returns (3 steps).
* `row_plain`: from `RowIn` (word 24, lazy mode, frame not the root, the drawn record and the
  `n` partner slots in range) a `Plain` run of at most `4n + 18` steps ends in `RowOut`. Either no
  partner label equals the drawn label, and the run is back at the seek word with STEP advanced
  and CUR cleared (`incWord`). Or `i < n` is the first equal partner, and the run is at the
  matched word with CUR saved past it and x17/x18 ordered by the side bit. The step count is
  exact per outcome: `4n + 18` for the advance, `4i + 22` for a hit at `i`. Only the state
  doubleword of the frame is written.

No hypotheses beyond each lemma's own.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose seekPC)
open TopSeek (loc Span Kept Write Range Cursor stateAddr incWord current clipped slot rowPC rowCost
  Skipped)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {l : Layer} {s t u : MachineState} {n : ℕ}

private def matchedBlocks (l : Layer) : SignerLog.Scan.Walk.Blocks :=
  [(loc (seekPC l) 43,((LogHeap.Seek.words l).drop 43).take 8)]

/-- The matched branch on the window slice. -/
theorem block_matched (l : Layer) :
    TopSeek.Matched (LogHeap.Seek.block l) (seekPC l) (LowerSeek.matchedIndex (seekPC l)) := by
  intro s pc valid
  obtain ⟨t,run,rest⟩ := (LowerFrames.site l).matched pc valid
  have old : SignerLog.Scan.Walk.Placed Signer.image (matchedBlocks l) := by
    cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  have new : SignerLog.Scan.Walk.Placed (LogHeap.Seek.block l) (matchedBlocks l) :=
    ⟨CodeAt.sub (LogHeap.Seek.placed l) 43 8 (by cases l <;> decide),trivial⟩
  have ok : SignerLog.Scan.Walk.test (matchedBlocks l) 5 s.pc := by
    rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(SignerLog.Scan.Walk.transfer l (im := LogHeap.Seek.block l) old new ok run le_rfl).1,rest⟩

/-- Word 38 calls the scan helper. -/
theorem block_scan (pc : s.pc = loc (seekPC l) 38) :
    Steps (LogHeap.Seek.block l) s 1 1 (LogHeads.scanning l s) := by
  have site := CodeAt.sub (LogHeap.Seek.placed l) 38 1 (by cases l <;> decide)
  have e : ((LogHeap.Seek.words l).drop 38).take 1 = [choose l 0x22c000ef 0xf58ff0ef 0xc55fe0ef] := by
    cases l <;> rfl
  rw [e] at site
  have at0 : s.pc = seekPC l + BitVec.ofNat 64 (4 * 38) + BitVec.ofNat 64 (4 * 0) := by
    rw [pc]; exact (BitVec.add_zero _).symm
  cases l
  · refine LogHeads.Append.one (m := .jal .x1 (0x3c18 - LogHeads.scanPC .ht2))
      (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x1 (0x3c18 - LogHeads.scanPC .ht1))
      (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl
  · refine LogHeads.Append.one (m := .jal .x1 (0x3c18 - LogHeads.scanPC .ht0))
      (CodeAt.fetch_at site 0 _ rfl s at0) rfl rfl ?_
    rw [Micro.exec,pc]; rfl

/-- Below the root the helper reads the drawn label and returns. -/
theorem deeper_plain (pc : t.pc = 0x3c18) (valid : accessValid (t.getReg .x20 + 24) 4 = true)
    (deep : t.getReg .x4 ≠ t.getReg .x6) :
    Plain l t ((LogHeads.Scan.tagged t).setPC (t.getReg .x1 &&& ~~~1#64)) 3 := by
  have site : CodeAt (SignerLog.Scan.PathWindow.slice 0x3c18 LogHeads.Scan.scanWords) 0x3c18
      LogHeads.Scan.scanWords :=
    SignerLog.Scan.PathWindow.slice_at (by decide) (by decide) (by decide)
  have run := LogHeads.Scan.deeper site pc valid deep
  have clear : ∀ a : MachineState, (0x3c18 : Word).toNat ≤ a.pc.toNat →
      a.pc.toNat < (0x3c18 : Word).toNat + 4 * LogHeads.Scan.scanWords.length →
      ¬ SignerLog.Scan.TargetStages.stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have r := SignerLog.Scan.PathWindow.slice_run LogHeads.Scan.scanSite clear run
  exact ⟨r.1,r.2⟩

/-- The inputs of a nonroot lazy row at seek word 24. -/
structure RowIn (l : Layer) (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = loc (seekPC l) 24
  lazy : s.getReg .x7 = 0
  deep : s.getReg .x4 ≠ s.getReg .x6
  frame : Span (s.getReg .x4) 64
  partner : Span (s.getReg .x8) 64
  drawn : Span (s.getReg .x9) 64
  cur : Span (current s) 32
  space : Span (s.getReg .x16) (32 * n)
  last : (clipped s).toNat = (s.getReg .x16).toNat + 32 * n

/-- No partner among the first `n` carries the drawn label. -/
def skipLabels (s : MachineState) (n : ℕ) : Prop :=
  ∀ i < n, TopSeek.label s (current s) ≠ TopSeek.label s (slot s i)

/-- The end of a row. -/
def RowOut (l : Layer) (s t : MachineState) (n k : ℕ) : Prop :=
  RegsPreserved (.x1 :: TopSeek.scratch) s t ∧ t.getReg .x4 = s.getReg .x4 ∧
  (∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a) ∧
  ((skipLabels s n ∧ t.pc = seekPC l ∧ t.getMem (stateAddr s) = incWord s ∧ k = 4 * n + 18) ∨
   ∃ i < n, skipLabels s i ∧ TopSeek.label s (current s) = TopSeek.label s (slot s i) ∧
     t.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)) ∧
     t.getMem (stateAddr s) =
       replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32) ∧
     t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s) ∧
     t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i) ∧ k = 4 * i + 22)

theorem row_plain (d : RowIn l s n) :
    ∃ t k, Plain l s t k ∧ k ≤ 4 * n + 18 ∧ RowOut l s t n k := by
  obtain ⟨v,run1,pc1,r⟩ := (LogHeap.Seek.shared l).range d.pc d.partner d.drawn
  have bt : TopSeek.batch s = false := by simp [TopSeek.batch,d.lazy]
  have rc : rowCost s = 9 := by simp [rowCost,bt]
  have rp : rowPC s = 38 := by simp [rowPC,bt]
  rw [rc] at run1
  rw [rp] at pc1
  have run2 := block_scan pc1
  have p12 := seek_plain (run1.trans run2)
  have v20 : v.getReg .x20 = current s := r.drawPtr
  have valid : accessValid ((LogHeads.scanning l v).getReg .x20 + 24) 4 = true := by
    change accessValid (v.getReg .x20 + 24) 4 = true
    rw [v20]; exact d.cur.load 24 (by decide) (by decide)
  have deep : (LogHeads.scanning l v).getReg .x4 ≠ (LogHeads.scanning l v).getReg .x6 := by
    change v.getReg .x4 ≠ v.getReg .x6
    rw [r.frame,r.regs .x6 (by decide)]; exact d.deep
  have p3 := deeper_plain (l := l) rfl valid deep
  let u := (LogHeads.Scan.tagged (LogHeads.scanning l v)).setPC
    ((LogHeads.scanning l v).getReg .x1 &&& ~~~1#64)
  have upc : u.pc = loc (seekPC l) 39 := by
    show ((LogHeads.scanning l v).getReg .x1 &&& ~~~1#64) = _
    simp only [LogHeads.scanning,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (show Reg.x1 ≠ Reg.x0 by decide)]
    cases l <;> decide
  have umem : u.mem = s.mem := r.mem
  have uv (x : Reg) (h1 : x ≠ .x1) (h21 : x ≠ .x21) : u.getReg x = v.getReg x := by
    simp only [u,LogHeads.Scan.tagged,LogHeads.scanning,MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ h21.symm,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h1.symm]
  have ureg (x : Reg) (hx : x ∉ (.x1 :: TopSeek.scratch)) : u.getReg x = s.getReg x := by
    rw [uv x (by rintro rfl; exact hx (by decide)) (by rintro rfl; exact hx (by decide))]
    exact r.regs x (fun m => hx (List.mem_cons_of_mem _ m))
  have u4 : u.getReg .x4 = s.getReg .x4 := (uv .x4 (by decide) (by decide)).trans r.frame
  have u13 : u.getReg .x13 = s.getReg .x13 := (uv .x13 (by decide) (by decide)).trans r.step
  have u14 : u.getReg .x14 = s.getReg .x14 := (uv .x14 (by decide) (by decide)).trans r.side
  have u16 : u.getReg .x16 = s.getReg .x16 := (uv .x16 (by decide) (by decide)).trans r.cursor
  have u20 : u.getReg .x20 = current s := (uv .x20 (by decide) (by decide)).trans r.drawPtr
  have u22 : u.getReg .x22 = clipped s := (uv .x22 (by decide) (by decide)).trans r.stop
  have lab (p : Word) : TopSeek.label u p = TopSeek.label s p := by
    rw [TopSeek.label,TopSeek.word,MachineState.getMem,umem]; rfl
  have slt (i : ℕ) : slot u i = slot s i := by rw [slot,u16]; rfl
  have key : u.getReg .x21 = TopSeek.label s (current s) := by
    have e : u.getReg .x21 = LogHeads.Scan.label (LogHeads.scanning l v) := by
      simp only [u,LogHeads.Scan.tagged,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (show Reg.x21 ≠ Reg.x0 by decide)]
    rw [e,LogHeads.Scan.label,LogHeads.Append.pointer,TopSeek.label,
      TopSeek.word_eq_getWord32 d.cur.1]
    change ((LogHeads.scanning l v).getWord32 (v.getReg .x20 + 24)).zeroExtend 64 = _
    rw [v20]
    simp only [MachineState.getWord32,LogHeads.scanning,MachineState.setPC,MachineState.setReg,r.mem]
    rfl
  obtain ⟨t,k,run4,out⟩ := (LogHeap.Seek.shared l).partners (block_matched l) upc
    (by rw [u4]; exact d.frame) n (by rw [u16]; exact d.space) (by rw [u22,u16]; exact d.last)
  have p4 := seek_plain run4
  have conv (w : Word) (W : Write u t w) :
      RegsPreserved (.x1 :: TopSeek.scratch) s t ∧ t.getReg .x4 = s.getReg .x4 ∧
        (∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a) ∧ t.getMem (stateAddr s) = w := by
    have sa : stateAddr u = stateAddr s := by rw [stateAddr,stateAddr,u4]
    refine ⟨fun x hx => (W.regs x (fun m => hx (List.mem_cons_of_mem _ m))).trans (ureg x hx),
      W.frame.trans u4,fun a ne => ?_,sa ▸ W.stored⟩
    rw [W.keep a (by rw [sa]; exact ne),MachineState.getMem,umem]; rfl
  have skp {m : ℕ} (no : Skipped u m) : skipLabels s m := by
    intro i hi
    rw [← key,← lab,← slt]
    exact (no i hi).2
  refine ⟨t,9 + 1 + (3 + k),p12.trans (p3.trans p4),?_,?_⟩
  · rcases out with ⟨_,_,_,e⟩ | ⟨i,hi,_,_,_,_,_,_,e⟩ <;> omega
  rcases out with ⟨no,tpc,W,hk⟩ | ⟨i,hi,no,eq,tpc,W,x17,x18,hk⟩
  · obtain ⟨a1,a2,a3,a4⟩ := conv _ W
    refine ⟨a1,a2,a3,.inl ⟨skp no,tpc,?_,by omega⟩⟩
    rw [a4,incWord,incWord,stateAddr,stateAddr,u4,u13,MachineState.getMem,MachineState.getMem,umem]
  · obtain ⟨a1,a2,a3,a4⟩ := conv _ W
    refine ⟨a1,a2,a3,.inr ⟨i,hi,skp no,?_,tpc,?_,?_,?_,by omega⟩⟩
    · rw [← key,eq,lab,slt]
    · rw [a4,stateAddr,stateAddr,u4,slt,MachineState.getMem,MachineState.getMem,umem]
    · rw [x17,u14,u20,slt]
    · rw [x18,u14,u20,slt]

end Alias29.U2752.LogHeap.Logical
