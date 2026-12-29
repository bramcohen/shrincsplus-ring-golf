import SignLogDescent2752

/-! See docs/reduction/SignLogSibling2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open LowerFrames (Header Descent)
open TopSeek (word field Span Kept AfterZero word_eq_getWord32)
open Tip (parentPtr siblingPtr)

variable {l : Layer} {r u s t z y : MachineState} {h : Hash} {a : BitVec 256}

theorem draw_saved (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z)
    (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    ∃ y, Steps (LogHeap.Seek.block l) z 21 21 y ∧ y.pc = seekPC l ∧ AfterZero (parentPtr l) z y := by
  have ptr := (saved.regs .x4 (by decide)).trans out.node
  have lo := (head_span l).1
  have mode := (saved.regs .x7 (by decide)).trans out.batch
  have parent : field z 20 = parentPtr l := by
    rw [field,ptr,word]
    have keep := saved.mem (addr (LowerFrames.cut l) + 16) (by cases l <;> decide)
      (.inl (lt_of_lt_of_le (by cases l <;> decide) lo))
    rw [show alignToDword (BitVec.ofNat 64 20) = 16 from rfl,keep]
    have p := (first_slot out init).parent
    rw [TopHash.parent,out.node] at p
    exact p
  have step : word z (parentPtr l) 24 = 0 := by
    have f := init.toReady.read (LowerFrames.cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
    have keep := saved.mem (parentPtr l + 24) (by cases l <;> decide)
      (.inl (lt_of_lt_of_le (by cases l <;> decide) lo))
    have old : word z (parentPtr l) 24 = word s (parentPtr l) 24 := by
      rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
        keep,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    rw [old,word_eq_getWord32 (by cases l <;> decide)]
    exact (congrArg (BitVec.zeroExtend 64) f.step).trans rfl
  have start : word z (z.getReg .x4) 0 = headSlot l := by
    rw [word,ptr,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact saved.start
  apply (LogHeap.Seek.shared l).zero_draw saved.pc mode parent step
  · rw [ptr]; unfold Span; cases l <;> decide
  · unfold Span; cases l <;> decide
  · rw [ptr]; unfold Span; cases l <;> decide
  · rw [start]
    exact ⟨(head_span l).2.2,le_trans (Nat.add_le_add_right (head_span l).2.1 32) (by decide)⟩

private theorem read_back (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z)
    (out : Tip.Landed h l u s t) (draw : AfterZero (parentPtr l) z y)
    (p : Word) (pick : p = parentPtr l ∨ p = siblingPtr l)
    (off : Nat) (ho : off ∈ [4,8,16]) : word y p off = word s p off := by
  let q := p + alignToDword (BitVec.ofNat 64 off)
  have range : q ≠ parentPtr l + 24 ∧ q ≠ addr (LowerFrames.cut l) ∧
      0x2060 ≤ q.toNat ∧ q.toNat < 0xc0000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases pick with rfl|rfl <;> rcases ho with rfl|rfl|rfl <;> cases l <;> decide
  obtain ⟨step,node,lo,hi⟩ := range
  have old := (draw.keep q step).trans ((saved.mem _ node
    (.inl (lt_of_lt_of_le hi (head_span l).1))).trans (out.mem _ (.inr lo)))
  unfold q at old
  rw [word,word,old]

theorem saved_sibling (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z)
    (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    ∃ y v, Steps (LogHeap.Seek.block l) z 45 45 v ∧ AfterZero (parentPtr l) z y ∧ Kept y v ∧
      v.pc = tipPC l ∧ v.getReg .x4 = siblingPtr l := by
  obtain ⟨y,run,pc,draw⟩ := draw_saved saved out init
  have root := (draw.regs .x6 (by decide)).trans ((saved.regs _ (by decide)).trans out.root)
  have header : Header y (parentPtr l) (addr (LowerFrames.cut l)) :=
    header_installed init.toReady (j := LowerFrames.cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
      (by cases l <;> rfl) (read_back saved out draw _ (.inl rfl))
  have right : Header y (siblingPtr l) 0 :=
    header_installed init.toReady (j := LowerFrames.cut l + 1) (by cases l <;> decide) (by cases l <;> decide)
      (by cases l <;> rfl) (read_back saved out draw _ (.inr rfl))
  have path : Descent y (parentPtr l) 1 (siblingPtr l) :=
    .draw (by rw [root]; cases l <;> decide) header (by cases l <;> decide) draw.cursor
      (y := siblingPtr l) (by rw [draw.step]; cases l <;> rfl)
      (.tip (by rw [root]; cases l <;> decide) right)
  obtain ⟨v,lower,tip,node,kept⟩ := descent_run path pc draw.frame draw.mode
  exact ⟨y,v,run.trans lower,draw,kept,tip,node⟩

private theorem second_leaf (l : Layer) :
    LowerFrames.leaf l (LowerFrames.cut l + 1) (LowerFrames.origin l (LowerFrames.cut l + 1)) = 1 := by
  rw [LowerFrames.leaf_index (by cases l <;> decide) (by cases l <;> decide)]
  cases l <;> rfl

theorem next_sibling (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z)
    (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    ∃ v, Steps (LogHeap.Seek.block l) z 45 45 v ∧ Tip.Second l z v := by
  obtain ⟨y,v,path,draw,keep,pc,ptr⟩ := saved_sibling saved out init
  have mem (q : Word) (ne : q ≠ parentPtr l + 24) : v.getMem q = z.getMem q :=
    (congrFun keep.mem q).trans (draw.keep q ne)
  have f := init.toReady.read (LowerFrames.cut l + 1) (by cases l <;> decide) (by cases l <;> decide)
  have tip : LowerFrames.count l / 2 ≤ LowerFrames.cut l + 1 := by cases l <;> decide
  have same (d : Word) (hd : d ∈ [0,32,40]) :
      v.getMem (siblingPtr l + d) = s.getMem (siblingPtr l + d) := by
    let q := siblingPtr l + d
    have facts : q ≠ parentPtr l + 24 ∧ q ≠ addr (LowerFrames.cut l) ∧ 0x2060 ≤ q.toNat ∧
        q.toNat < 0xc0000 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl <;> cases l <;> decide
    obtain ⟨par,node,lo,hi⟩ := facts
    exact (mem q par).trans ((saved.mem _ node
      (.inl (lt_of_lt_of_le hi (head_span l).1))).trans (out.mem _ (.inr lo)))
  have read (off : Nat) (ho : off ∈ [0,4,40]) :
      word v (siblingPtr l) off = (s.getWord32 (siblingPtr l + w off)).zeroExtend 64 := by
    rw [←word_eq_getWord32 (by cases l <;> decide),word,word,same]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl <;> decide
  refine ⟨v,path,pc,ptr,?_,?_,?_,?_,?_,draw.regs.trans keep.regs
    (fun _ h => h) (fun _ h => h),mem⟩
  · rw [word,MachineState.getMem,keep.mem]
    exact draw.step
  · rw [word,MachineState.getMem,keep.mem]
    exact draw.cursor
  · rw [read 40 (by decide)]
    refine (congrArg (BitVec.zeroExtend 64) (f.triple tip)).trans ?_
    rw [second_leaf]
    rfl
  · rw [same 32 (by decide),siblingPtr,f.header,LowerFrames.header,
      if_neg (Nat.not_lt.mpr tip),second_leaf]
    cases l <;> rfl
  · rw [read 4 (by decide),read 0 (by decide)]
    exact (congrArg (BitVec.zeroExtend 64) f.finish).trans
      (congrArg (BitVec.zeroExtend 64) f.start).symm

theorem sibling_prefix (saved : Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l)
      (Tip.firstAnswer l h u) t z)
    (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    ∃ v, Prefix image h (stop l) z v 45 ∧ TracePrefix h (stop l) z v 45 [] ∧
      Tip.Second l z v ∧ LowerFrame z v := by
  obtain ⟨v,run,next⟩ := next_sibling saved out init
  have clear : ∀ a : MachineState, (seekPC l).toNat ≤ a.pc.toNat →
      a.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨x,y⟩ := (slice_run (LogHeap.Seek.installed l) clear run).2.sound h
  refine ⟨v,x,y,next,LowerFrame.of_full ?_⟩
  intro a ha
  have band := (away ha).2
  apply next.mem
  rintro rfl
  cases l <;> exact absurd band (by decide)

theorem to_sibling (h : Hash) (f : LogHeap.First l u s) :
    ∃ t z v k, Prefix image h (stop l) s v (31 + Tip.replySteps l + k + 45) ∧
      TracePrefix h (stop l) s v (31 + Tip.replySteps l + k + 45)
        (LowerFrames.Packet.query l u :: extraCalls l (replied l h u s)
          (h (LowerFrames.Packet.query l u))) ∧
      k ≤ 23 ∧ Tip.Landed h l u s t ∧
      Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t z ∧
      Tip.Second l z v ∧ LowerFrame s v := by
  obtain ⟨t,z,k,path,calls,cap,out,saved,fr⟩ := first_save h f
  obtain ⟨v,steps,trace,next,last⟩ := sibling_prefix saved out f
  exact ⟨t,z,v,k,path.trans steps,by simpa only [List.append_nil] using calls.trans trace,
    cap,out,saved,next,fr.trans last⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
