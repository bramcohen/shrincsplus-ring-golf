import SignLowerTip

/-! Lazy seek paths through lower frames. A free nonroot frame with
zero cursor descends according to the live STEP low bit. Every test
and draw preserves memory, so all the premises can be read at entry. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
open TopSeek (Span Kept word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {l : Layer} {j d : Nat} {p q x : Word}

/-- END, LIMIT and LEFT are the only fields needed for the seek test. -/
structure Header (s : MachineState) (p x : Word) : Prop where
  span : Span p 64
  free : (TopSeek.word s p 4).ult (TopSeek.word s p 8) = true
  left : TopSeek.word s p 16 = x

theorem frame_span (hi : j < count l) : Span (addr j) 64 := by
  have h := hi.trans_le (count_le l)
  refine ⟨aligned h rfl,?_⟩
  rw [addr_nat h.le,base]
  unfold MEMORY_BYTES
  omega

/-- Build the test from surviving installation words even when
the STEP/CUR word or fields in other frames have changed. -/
theorem Header.installed (ready : Ready l u s) (lo : 2 ≤ j) (hi : j < count l)
    (left : ((if j < count l / 2 then (w j <<< (7 : Nat)) + 0x92000 else 0).truncate 32).zeroExtend 64 = x)
    (same : ∀ off ∈ [4,8,16], TopSeek.word t (addr j) off = TopSeek.word s (addr j) off) :
    Header t (addr j) x := by
  have f := ready.read j (by omega) hi
  have span := frame_span hi
  have rd := word_eq_getWord32 span.1 s
  refine ⟨span,?_,?_⟩
  · rw [same 4 (by decide),same 8 (by decide),rd,rd]
    change ((s.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((s.getWord32 (addr j + 8)).zeroExtend 64) = true
    rw [f.finish,f.limit,room lo hi]
  · rw [same 16 (by decide),rd]
    exact (congrArg (BitVec.zeroExtend 64) f.left).trans left

private theorem Header.visit (pc : t.pc = seekPC l) (ptr : t.getReg .x4 = p)
    (nr : p ≠ t.getReg .x6) (f : Header t p x) :
    ∃ y, Steps image t 6 6 y ∧ y.pc = TopSeek.loc (seekPC l) (if x = 0 then 65 else 6) ∧
      y.getReg .x4 = p ∧ Kept t y := by
  have root : TopSeek.root t = false := by
    rw [TopSeek.root,ptr]; exact beq_eq_false_iff_ne.mpr nr
  have free : TopSeek.full t = false := by
    rw [TopSeek.full,TopSeek.field,TopSeek.field,ptr,f.free]; rfl
  have tip : TopSeek.tip t = (x == 0) := by rw [TopSeek.tip,TopSeek.field,ptr,f.left]
  obtain ⟨y,path,here,pos,keep⟩ := (site l).seek pc (ptr.symm ▸ f.span)
  simp only [LowerSeek.seekPC,TopSeek.seekCost,root,free,tip,Bool.false_eq_true,if_false,
    beq_iff_eq] at path here
  exact ⟨y,path,here,pos.trans ptr,keep⟩

theorem Header.descend (f : Header s p x) (pc : s.pc = seekPC l)
    (ptr : s.getReg .x4 = p) (mode : s.getReg .x7 = 0)
    (nr : p ≠ s.getReg .x6) (child : x ≠ 0) (cursor : TopSeek.word s p 28 = 0) :
    ∃ y, Steps image s 18 18 y ∧ y.pc = seekPC l ∧
      y.getReg .x4 = x + TopSeek.offset (TopSeek.word s p 24) ∧ Kept s y := by
  obtain ⟨v,go,here,pos,keep⟩ := f.visit pc ptr nr
  rw [if_neg child] at here
  obtain ⟨y,path,resume,done⟩ := (site l).shared.join here (by rw [pos]; exact f.span)
  have same (k : Nat) : TopSeek.field v k = TopSeek.word s p k := by
    rw [TopSeek.field,pos,TopSeek.word,TopSeek.word,MachineState.getMem,MachineState.getMem,keep.mem]
  have empty : TopSeek.live v = false := by rw [TopSeek.live,same,cursor]; rfl
  have idle : TopSeek.batch v = false := by rw [TopSeek.batch,keep.regs _ (by decide),mode]; rfl
  have frame := done.frame
  simp only [TopSeek.joinCost,TopSeek.joinPC,empty,idle,Bool.false_eq_true,
    Bool.false_or,if_false] at path resume frame
  rw [TopSeek.draw,same,same,f.left] at frame
  rw [TopSeek.loc,Nat.mul_zero,BitVec.add_zero] at resume
  exact ⟨y,go.trans path,resume,frame,keep.trans done.toKept⟩

/-- A path from the current frame to a tip, indexed by the number
of internal draws. The target of each draw uses its actual STEP. -/
inductive Descent (s : MachineState) : Word → Nat → Word → Prop where
  | tip {p : Word} (nr : p ≠ s.getReg .x6) (test : Header s p 0) : Descent s p 0 p
  | draw {p x y q : Word} {d : Nat} (nr : p ≠ s.getReg .x6) (test : Header s p x)
      (child : x ≠ 0) (cursor : TopSeek.word s p 28 = 0) (edge : x + TopSeek.offset (TopSeek.word s p 24) = y)
      (tail : Descent s y d q) : Descent s p (d+1) q

private theorem read (keep : Kept s t) (p : Word) (off : Nat) :
    TopSeek.word t p off = TopSeek.word s p off := by
  rw [TopSeek.word,TopSeek.word,MachineState.getMem,MachineState.getMem,keep.mem]

private theorem Header.move (test : Header s p x) (keep : Kept s t) : Header t p x :=
  ⟨test.span,by rw [read keep,read keep]; exact test.free,by rw [read keep]; exact test.left⟩

private theorem Descent.follow (path : Descent s p d q) (pc : t.pc = seekPC l)
    (ptr : t.getReg .x4 = p) (idle : t.getReg .x7 = 0) (keep : Kept s t) :
    ∃ v, Steps image t (18*d + 6) (18*d + 6) v ∧ v.pc = tipPC l ∧
      v.getReg .x4 = q ∧ Kept t v := by
  induction path generalizing t with
  | tip nr test =>
    obtain ⟨v,step,next,node,same⟩ := (test.move keep).visit pc ptr
      (by rw [keep.regs _ (by decide)]; exact nr)
    exact ⟨v,step,next,node,same⟩
  | @draw p x y q d nr test child cursor edge tail ih =>
    obtain ⟨v,step,next,node,same⟩ := (test.move keep).descend pc ptr idle
      (by rw [keep.regs _ (by decide)]; exact nr) child
      (by rw [read keep]; exact cursor)
    rw [read keep,edge] at node
    obtain ⟨w,run,here,pos,last⟩ := ih next node ((same.regs _ (by decide)).trans idle)
      (keep.trans same)
    rw [show 18*(d+1)+6 = 18+(18*d+6) by omega]
    exact ⟨w,step.trans run,here,pos,same.trans last⟩

theorem Descent.run (path : Descent s p d q) (pc : s.pc = seekPC l)
    (ptr : s.getReg .x4 = p) (idle : s.getReg .x7 = 0) :
    ∃ v, Steps image s (18*d + 6) (18*d + 6) v ∧ v.pc = tipPC l ∧
      v.getReg .x4 = q ∧ Kept s v :=
  path.follow pc ptr idle ⟨.refl _ _,rfl⟩

#print axioms Header.installed
#print axioms Header.descend
#print axioms Descent.run
end Alias29.U2752.LowerFrames
