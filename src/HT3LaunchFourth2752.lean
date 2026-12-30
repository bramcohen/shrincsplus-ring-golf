import HT3LaunchThirdStore2752

/-! The leaf-two twin scan and STEP-zero partner scan are both
empty. Return to frame 257, then descend to its other child. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000

variable {m : Mode} {h : Hash} {s t u v w y : MachineState}
  {seed : BitVec 128} {ra sp : Word}

structure ThirdReturn (m : Mode) (u w : MachineState) (k : Nat) : Prop where
  pc : w.pc = seek m
  frame : w.getReg .x4 = addr 257
  mode : w.getReg .x7 = 0
  step : word w (addr 257) 24 = 1
  cursor : word w (addr 257) 28 = 0
  start : word w (addr 514) 0 = 0x4bbe20
  finish : (extractWord32 (w.getMem (addr 514)) 1).toNat = 0x4bbe40
  keep : ∀ p, p ≠ addr 514 → p ≠ addr 257 + 24 → w.getMem p = u.getMem p
  regs : RegsPreserved ([.x16,.x19,.x26] ++ scratch) u w
  trace : ∃ x, Steps m.image u k k x ∧ TopTwins.Exit u x 0 (seek m + 0x238) ∧
    Steps m.image x 21 21 w ∧ AfterZero (addr 257) x w

theorem ThirdEntry.up (e : ThirdEntry m h s v u) (a : ThirdSeek m h s v)
    (r : Loaded m h seed ra sp s) :
    ∃ w k, Steps m.image u (k+21) (k+21) w ∧ k ≤ 8 ∧ ThirdReturn m u w k := by
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have code : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have mode := (e.regs .x7 (by decide)).trans a.mode
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,k,run,cost,out⟩ := ready.run twins e.pc
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have keep (p : Word) (ne : p ≠ addr 514) : x.getMem p = u.getMem p := by
    rw [rest p (by rw [e.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  obtain ⟨t,_,tip,_⟩ := e.trace
  have parent : field x 20 = addr 257 := by
    rw [field,node,word,keep _ (by decide),e.keep _ (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  have step : word x (addr 257) 24 = 0 := by
    rw [word,keep _ (by decide),e.keep _ (by decide) (by decide),
      a.keep _ (by unfold thirdSafe; decide)]
    exact r.branch_fields.step257
  have old := out.start
  rw [e.frame] at old
  have start : word x (addr 514) 0 = 0x4bbe20 := by
    rw [← first_eq,first,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  obtain ⟨w,up,pc,back⟩ := code.zero_draw here ((out.regs _ (by decide)).trans mode)
    parent step (by rw [node]; unfold Span; decide) (by unfold Span; decide)
    (by rw [node]; unfold Span; decide) (by rw [node,start]; unfold Span; decide)
  refine ⟨w,k,run.trans up,cost,pc,back.frame,back.mode,back.step,back.cursor,?_,?_,
    fun p b c => (back.keep p c).trans (keep p b),
    out.regs.trans back.regs (by decide) (by decide),x,run,out,up,back⟩
  · rw [word,back.keep _ (by decide)]
    exact start
  · have last := out.newEnd
    rw [e.frame,e.slot] at last
    rw [back.keep _ (by decide)]
    exact last

/-- The third entry and its return occur on the way to the fourth
seek. The memory exceptions below are the two new frame stores. -/
structure FourthSeek (m : Mode) (h : Hash) (s y : MachineState) (k : Nat) : Prop where
  pc : y.pc = seek m
  frame : y.getReg .x4 = addr 515
  mode : y.getReg .x7 = 0
  step : word y (addr 257) 24 = 1
  cursor : word y (addr 257) 28 = 0
  start : word y (addr 514) 0 = 0x4bbe20
  finish : (extractWord32 (y.getMem (addr 514)) 1).toNat = 0x4bbe40
  record : ThirdRecord y (thirdAnswer h s)
  stack : y.getReg .x2 = s.getReg .x2
  tree : y.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ i ∈ FirstEntry.persistent, y.getReg i = s.getReg i
  keep : ∀ p, thirdSafe p → p ≠ addr 514 → p ≠ addr 257 + 24 → y.getMem p = s.getMem p
  marks : ∀ p, Retained.Bank p → y.getMem p = s.getMem p
  trace : ∃ v u w i j, i ≤ 22 ∧ j ≤ 8 ∧ k = i+j ∧
    Runs m h s v (205+i) (499+i) 2 ∧ ThirdSeek m h s v ∧
    Runs m h v u 68 215 1 ∧ ThirdEntry m h s v u ∧
    Steps m.image u (j+21) (j+21) w ∧ ThirdReturn m u w j ∧
    Steps m.image w 18 18 y ∧ Kept w y

theorem Loaded.fourth_seek_label (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ SavedDraw y ∧
      label y 0x4bbcb8 = 0 ∧ FourthSeek m h s y k := by
  obtain ⟨v,i,front,hi,saved,zero,a⟩ := r.third_seek_label
  obtain ⟨u,run,e⟩ := a.entry r
  obtain ⟨w,j,up,hj,b⟩ := e.up a r
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have reg (i : Reg) (hi : i ∈ Reg.x2 :: FirstEntry.persistent) : w.getReg i = v.getReg i := by
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (b.regs _ (by decide)).trans (e.regs _ (by decide))
  have same (p : Word) (safe : thirdSafe p) (left : p ≠ addr 514)
      (cur : p ≠ addr 257 + 24) : w.getMem p = s.getMem p := by
    have lo := safe.1
    have hi := safe.2.1
    rw [b.keep p left cur,e.keep p (.inr (by omega)) (.inl (by omega)),a.keep p safe]
  have room : (word w (addr 257) 4).ult (word w (addr 257) 8) = true := by
    unfold word
    rw [same _ (by unfold thirdSafe; decide) (by decide) (by decide),
      same _ (by unfold thirdSafe; decide) (by decide) (by decide)]
    exact r.branch_fields.room257
  have left : word w (addr 257) 16 = addr 514 := by
    rw [word,same _ (by unfold thirdSafe; decide) (by decide) (by decide)]
    exact r.branch_fields.left257
  have root := (reg .x6 (by decide)).trans a.ref
  obtain ⟨y,down,pc,ptr,kept⟩ := descend_child code b.pc b.frame (by rw [root]; decide)
    b.mode (by unfold Span; decide) room left (by decide) b.step b.cursor
  have move (p : Word) : y.getMem p = w.getMem p := congrFun kept.mem p
  have read (p : Word) (left : p ≠ addr 514) (cur : p ≠ addr 257 + 24) :
      y.getMem p = u.getMem p := (move _).trans (b.keep p left cur)
  have cost := LeafAll.join (LeafAll.join front run) (LeafAll.steps (up.trans down))
  refine ⟨y,i+j,LeafAll.price_eq cost (by omega) (by omega) rfl,by omega,saved.move ?_,?_,
    pc,ptr,(kept.regs _ (by decide)).trans b.mode,?_,?_,?_,?_,?_,
    (kept.regs _ (by decide)).trans ((reg _ (by decide)).trans a.stack),
    (read _ (by decide) (by decide)).trans (e.tree.trans a.tree),?_,
    fun p safe tip cur => (move p).trans (same p safe tip cur),?_,
    v,u,w,i,j,hi,hj,rfl,front,a,run,e,up,b,down,kept⟩
  · intro p hp
    refine (read p ?_ ?_).trans (e.keep p (.inr ?_) (.inl ?_))
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> decide
  · rw [label,word,read _ (by decide) (by decide),e.keep _ (by decide) (by decide)]
    exact zero
  · rw [word,move]; exact b.step
  · rw [word,move]; exact b.cursor
  · rw [word,move]; exact b.start
  · rw [move]; exact b.finish
  · obtain ⟨value,left,right,label,twin⟩ := e.record
    constructor <;> simp only [read 0x4bbe20 (by decide) (by decide),
      read 0x4bbe28 (by decide) (by decide),read 0x4bbe30 (by decide) (by decide),
      read 0x4bbe38 (by decide) (by decide)] <;> assumption
  · intro i hi
    refine Eq.trans ?_ ((reg i (List.mem_cons_of_mem _ hi)).trans (a.regs i hi))
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept.regs _ (by decide)
  · intro p bank
    have lo := bank.1
    rw [read p (by rintro rfl; exact absurd lo (by decide))
      (by rintro rfl; exact absurd lo (by decide)),
      e.keep p (.inr (by omega)) (.inr (by omega)),a.marks p bank]

theorem Loaded.fourth_seek_saved (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ SavedDraw y ∧ FourthSeek m h s y k := by
  obtain ⟨y,k,path,hk,d,_,tip⟩ := r.fourth_seek_label
  exact ⟨y,k,path,hk,d,tip⟩

theorem Loaded.fourth_seek (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ FourthSeek m h s y k := by
  obtain ⟨y,k,path,hk,_,tip⟩ := r.fourth_seek_saved
  exact ⟨y,k,path,hk,tip⟩

/-- Recover the one-block segment beginning at the seek on frame 514
with both pieces of the trace sharing the same intermediate state. -/
theorem FourthSeek.suffix {k : Nat} (f : FourthSeek m h s y k) :
    ∃ v i j, i ≤ 22 ∧ j ≤ 8 ∧ k = i+j ∧
      Runs m h s v (205+i) (499+i) 2 ∧ ThirdSeek m h s v ∧
      Runs m h v y (107+j) (254+j) 1 := by
  obtain ⟨v,u,w,i,j,hi,hj,hk,front,a,run,_,up,_,down,_⟩ := f.trace
  exact ⟨v,i,j,hi,hj,hk,front,a,LeafAll.price_eq
    (LeafAll.join run (LeafAll.steps (up.trans down))) (by omega) (by omega) rfl⟩

/-- The sibling seek has the original caller's link and stack, all
HASH ports and every installed field except the listed stores. -/
theorem FourthSeek.installed {k : Nat} (f : FourthSeek m h s y k)
    (r : Loaded m h seed ra sp s) :
    y.getReg .x6 = 0x92040 ∧ y.getReg .x2 = sp ∧ y.getMem 0xb2000 = ra ∧
      TopHash.Ports y ∧ ∃ x z, Frames.Heap 823 x z ∧
        ∀ p, installedWord p → p ≠ addr 514 → p ≠ addr 257 + 24 → y.getMem p = z.getMem p := by
  obtain ⟨v,_,_,_,_,_,_,a,_⟩ := f.suffix
  obtain ⟨port,x,z,heap,mem⟩ := a.installed r
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : y.getReg i = v.getReg i :=
    (f.regs i hi).trans (a.regs i hi).symm
  refine ⟨(reg _ (by decide)).trans a.ref,f.stack.trans r.stack,
    (f.keep _ (by unfold thirdSafe; decide) (by decide) (by decide)).trans r.link,
    ⟨(reg _ (by decide)).trans port.mode,(reg _ (by decide)).trans port.src,
      (reg _ (by decide)).trans port.bytes,(reg _ (by decide)).trans port.dst,
      (reg _ (by decide)).trans port.radix⟩,x,z,heap,?_⟩
  intro p ok left cur
  exact (f.keep p ok.2.2.2 left cur).trans ((a.keep p ok.2.2.2).symm.trans (mem p ok))

theorem keygen_fourth_seek (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t y i j k, Runs .keygen h s y i j 380727 ∧ i ≤ 29276819 ∧ j ≤ 87097436 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FourthSeek .keygen h t y k := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨y,k,path,le,out⟩ := loaded.fourth_seek
  exact ⟨t,y,_,_,k,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_fourth_seek (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState images2752 .sign (sk,msg)
    ∃ t y i j k, Runs .sign h s y i j 380727 ∧ i ≤ 31226811 ∧ j ≤ 89048664 ∧
      First sk h t ∧ FourthSeek .sign h t y k ∧ Retained.Range h s y 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨y,k,path,le,out⟩ := Loaded.fourth_seek loaded
  exact ⟨t,y,_,_,k,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,3,path⟩ marks.bound out.marks)⟩

#print axioms ThirdEntry.up
#print axioms Loaded.fourth_seek_label
#print axioms Loaded.fourth_seek_saved
#print axioms Loaded.fourth_seek
#print axioms FourthSeek.suffix
#print axioms FourthSeek.installed
#print axioms keygen_fourth_seek
#print axioms signer_fourth_seek
end Alias29.U2752.HT3.Launch
