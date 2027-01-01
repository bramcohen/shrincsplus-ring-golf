import HT3LaunchFourthStore2752
import HT3LaunchSibling2752

/-! Resume at frame 257 and compare the two live labels. The fourth
tip, its empty twin scan and the sibling match use one HASH together. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

/-- Relative to the seek on frame 515, only the packet, the right
record, frame 515's END and the parent cursor can have changed. -/
def fourthSafe (p : Word) : Prop :=
  (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) ∧
  (p.toNat < 0x4bbf88 ∨ 0x4bbfa8 ≤ p.toNat) ∧ p ≠ addr 515 ∧ p ≠ addr 257 + 24

structure SecondPair (m : Mode) (h : Hash) (s v w : MachineState) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = addr 257
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = 0x4bbe20
  right : w.getReg .x18 = 0x4bbf88
  step : word w (addr 257) 24 = 1
  cursor : word w (addr 257) 28 = 0x4bbe40
  start : word w (addr 515) 0 = 0x4bbf88
  finish : (extractWord32 (w.getMem (addr 515)) 1).toNat = 0x4bbfa8
  third : ThirdRecord w (thirdAnswer h s)
  fourth : TipRecord w 0x4bbf88 (fourthAnswer h s)
  tree : w.getMem 0x2008 = v.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, w.getReg i = v.getReg i
  keep : ∀ p, fourthSafe p → w.getMem p = v.getMem p
  trace : ∃ u x y, Runs m h v u 68 215 1 ∧
    FreshEntry m h v u (addr 515) 0x4bbf88 (fourthAnswer h s) ∧
    Steps m.image u 4 4 x ∧ TopTwins.Exit u x 0 (seek m + 0x238) ∧
    Steps m.image x 6 6 y ∧ FirstRight m y (addr 257) 0x4bbe20 0x4bbf88 ∧
    Steps m.image y 19 19 w ∧ SiblingPair m y w (addr 257) 0x4bbe20 0x4bbf88

theorem SecondPair.marks (b : SecondPair m h s v t) :
    ∀ p, Retained.Bank p → t.getMem p = v.getMem p := by
  intro p bank
  have lo := bank.1
  apply b.keep
  refine ⟨.inr (by omega),.inr (by omega),?_,?_⟩ <;> rintro rfl <;> exact absurd lo (by decide)

theorem FourthSeek.second_pair (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ w, Runs m h v w 97 244 1 ∧ SecondPair m h s v w := by
  obtain ⟨u,path,e⟩ := a.entry r
  have tip := a.fresh r
  have mode := (e.regs .x7 (by decide)).trans a.mode
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,run,out⟩ := empty_twins ready twins e.pc mode
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have keep (p : Word) (ne : p ≠ addr 515) : x.getMem p = u.getMem p := by
    rw [rest p (by rw [e.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  have back (p : Word) (ne : p ≠ addr 515)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbf88 ∨ 0x4bbfa8 ≤ p.toNat) :
      x.getMem p = v.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have parent : field x 20 = addr 257 := by
    rw [field,node,word,back _ (by decide) (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame] at q
    exact q
  have sib : x.getReg .x4 ^^^ 64 = addr 514 := by rw [node]; rfl
  obtain ⟨y,next,dest,kept,frame,draw,other,st,side,cursor⟩ := resume code here
    (by rw [node]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [sib]; unfold Span; decide)
  have step : word x (field x 20) 24 = 1 := by
    rw [parent,word,back _ (by decide) (by decide) (by decide)]
    exact a.step
  have same (p : Word) : y.getMem p = x.getMem p := congrFun kept.mem p
  have old := out.start
  rw [e.frame] at old
  rw [sib,first_eq,word,back _ (by decide) (by decide) (by decide)] at cursor
  rw [step] at st side
  have start : word y (addr 515) 0 = 0x4bbf88 := by
    rw [← first_eq,first,same,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame] at q
    exact q
  have d : FirstRight m y (addr 257) 0x4bbe20 0x4bbf88 := by
    refine ⟨dest,frame.trans parent,?_,st,side,cursor.trans a.start,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans mode)
    · rw [draw,node]; exact start
    · rw [other,sib,word,same,back _ (by decide) (by decide) (by decide)]
      exact a.start
    · rw [label,label,word,word,same,same,keep _ (by decide),
        back _ (by decide) (by decide) (by decide)]
      exact congrArg (BitVec.zeroExtend 64)
        (BitVec.eq_of_toNat_eq (e.record.label.trans a.record.label.symm))
    · rw [draw,node]; unfold Span; decide
    · rw [other,sib]; unfold Span; decide
    all_goals unfold Span; decide
  obtain ⟨w,compare,b⟩ := d.pair
  have read (p : Word) (ne : p ≠ addr 515) (cur : p ≠ addr 257 + 24) : w.getMem p = u.getMem p :=
    (b.keep p cur).trans ((same p).trans (keep p ne))
  have keptMem (p : Word) (safe : fourthSafe p) : w.getMem p = v.getMem p :=
    (read p safe.2.2.1 safe.2.2.2).trans (e.keep p safe.1 safe.2.1)
  refine ⟨w,LeafAll.join path (LeafAll.steps ((run.trans next).trans compare)),b.pc,b.frame,
    b.mode,b.left,b.right,?_,b.cursor,?_,?_,?_,?_,(read _ (by decide) (by decide)).trans e.tree,
    ?_,keptMem,u,x,y,path,e,run,out,next,d,compare,b⟩
  · rw [b.step,word,same,back _ (by decide) (by decide) (by decide)]
    exact a.step
  · rw [word,b.keep _ (by decide)]; exact start
  · have endEq := out.newEnd
    rw [e.frame,e.slot] at endEq
    rw [b.keep _ (by decide),same]; exact endEq
  · obtain ⟨val,left,right,lab,twin⟩ := a.record
    constructor <;> simp only [keptMem 0x4bbe20 (by unfold fourthSafe; decide),
      keptMem 0x4bbe28 (by unfold fourthSafe; decide),
      keptMem 0x4bbe30 (by unfold fourthSafe; decide),
      keptMem 0x4bbe38 (by unfold fourthSafe; decide)] <;> assumption
  · obtain ⟨lo,hi,val,left,right,lab,twin⟩ := e.record
    constructor <;> simp only [read 0x4bbf88 (by decide) (by decide),
      read (0x4bbf88+8) (by decide) (by decide),read (0x4bbf88+16) (by decide) (by decide),
      read (0x4bbf88+24) (by decide) (by decide)] <;> assumption
  · intro i hi
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (b.regs _ (by decide)).trans ((kept.regs _ (by decide)).trans
        ((out.regs _ (by decide)).trans (e.regs _ (by decide))))

#print axioms SecondPair.marks
#print axioms FourthSeek.second_pair
end Alias29.U2752.HT3.Launch
