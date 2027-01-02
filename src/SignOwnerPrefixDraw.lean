import SignOwnerSiblings

/-! At a nonroot seek in mode 1 the partner cursor may be live.
Otherwise total computes the number of completed child entries.
Both cases use the two fields of the actual STEP and CUR word. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

def node : Word := 0x101080
def parent : Word := 0x101040

theorem site (h : Tree) : OwnerSeek.Site h.seek := by
  cases h with
  | four => exact .four
  | five => exact .five
  | six => exact .six

structure Point (x : Word) : Prop where
  lo : 0x104000 ≤ x.toNat
  hi : x.toNat ≤ 2^24
  align : x.toNat % 8 = 0

structure Lane (s : MachineState) (p : Word) : Prop where
  span : Span p 64
  start : Point (TopSeek.first s p)
  stop : Point (word s p 44)
  reserve : (word s p 44).toNat + 32 ≤ 2^24
  order : (TopSeek.first s p).toNat ≤ (word s p 44).toNat

theorem Lane.move (l : Lane s p) (same : t.mem = s.mem) : Lane t p := by
  have a : TopSeek.first t p = TopSeek.first s p := by
    unfold TopSeek.first MachineState.getMem; rw [same]
  have b : word t p 44 = word s p 44 := by
    unfold word MachineState.getMem; rw [same]
  exact ⟨l.span,a.symm ▸ l.start,b.symm ▸ l.stop,by rw [b]; exact l.reserve,
    by rw [a,b]; exact l.order⟩

/-- The first pass may leave CUR nonzero. The maximum useful fresh
STEP is bounded by two 16 MiB lists of 32-byte records. -/
structure RowState (s : MachineState) (i : Nat) : Prop where
  frame : s.getReg .x4 = node
  rootEq : s.getReg .x6 = parent
  mode : s.getReg .x7 = 1
  kids : field s 16 = 0x101100
  step : field s 24 = w i
  bound : i ≤ 2^21
  cursor : field s 28 = 0 ∨ (Point (field s 28) ∧ i < 2^21)
  left : Lane s 0x101100
  right : Lane s 0x101140

theorem RowState.span (d : RowState s i) : Span (s.getReg .x4) 64 := by
  rw [d.frame]; unfold Span node; decide

theorem RowState.move (d : RowState s i) (keep : Kept s t)
    (ptr : t.getReg .x4 = s.getReg .x4) : RowState t i := by
  have fields (j : Nat) : field t j = field s j := by
    unfold field word MachineState.getMem
    rw [ptr,keep.mem]
  exact ⟨ptr.trans d.frame,(keep.regs _ (by decide)).trans d.rootEq,
    (keep.regs _ (by decide)).trans d.mode,(fields _).trans d.kids,(fields _).trans d.step,
    d.bound,by rw [fields]; exact d.cursor,d.left.move keep.mem,d.right.move keep.mem⟩

theorem bit (v : Word) : side v = 0 ∨ side v = 1 := by
  apply or_iff_not_imp_left.mpr
  intro ne
  have one : (side v).toNat < 2 := by
    unfold side
    rw [BitVec.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  apply BitVec.eq_of_toNat_eq
  have nz : (side v).toNat ≠ 0 := fun e => ne (BitVec.eq_of_toNat_eq e)
  change _ = 1
  omega

structure Drawn (s : MachineState) (i : Nat) : Prop where
  step : s.getReg .x13 = w i
  bit : s.getReg .x14 = 0 ∨ s.getReg .x14 = 1
  partner : Lane s (s.getReg .x8)
  source : Lane s (s.getReg .x9)

theorem RowState.drawn (d : RowState s i) (child : TopSeek.Children s t) : Drawn t i := by
  refine ⟨child.step.trans d.step,by rw [child.bit]; exact bit _,?_,?_⟩
  · rw [child.partner,other,d.kids,offset]
    rcases bit (field s 24) with a|a <;> rw [a]
    · exact d.right.move child.mem
    · exact d.left.move child.mem
  · rw [child.drawn,draw,d.kids,offset]
    rcases bit (field s 24) with a|a <;> rw [a]
    · exact d.left.move child.mem
    · exact d.right.move child.mem

theorem Drawn.total_bound (d : Drawn s i) : (total s).toNat ≤ 2^20 := by
  have a : (startAt s .x8).toNat ≤ (complete s .x8).toNat := d.partner.order
  have b : (startAt s .x9).toNat ≤ (complete s .x9).toNat := d.source.order
  have p : (complete s .x8).toNat ≤ 2^24 := d.partner.stop.hi
  have q : (complete s .x9).toNat ≤ 2^24 := d.source.stop.hi
  have f : (complete s .x8 - startAt s .x8).toNat =
      (complete s .x8).toNat - (startAt s .x8).toNat := BitVec.toNat_sub_of_le a
  have add : (complete s .x8 - startAt s .x8 + complete s .x9).toNat =
      (complete s .x8 - startAt s .x8).toNat + (complete s .x9).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  rw [total,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

structure Prepared (s : MachineState) (i : Nat) : Prop extends Drawn s i where
  cursor : Point (s.getReg .x16)
  room : i < 2^21

theorem Drawn.resume (d : Drawn s i) (r : Row s t)
    (start : t.getReg .x16 = startAt s .x8) (test : done s = false) (bound : i ≤ 2^21) :
    Prepared t i := by
  refine ⟨⟨r.step.trans d.step,by rw [r.side]; exact d.bit,
    by rw [r.other]; exact d.partner.move r.mem,by rw [r.draw]; exact d.source.move r.mem⟩,
    by rw [start]; exact d.partner.start,?_⟩
  have lim := d.total_bound
  simp only [done,BitVec.ult,d.step,small (by omega : i ≤ 2^24),Bool.not_eq_false',
    decide_eq_true_eq] at test
  omega

/-- Run through the two possible entrances to the range computation.
A full prefix takes 4 instructions, while exhausting the lengths takes 25. -/
theorem prepare (pc : s.pc = h.seek) (a : RowState s i) :
    ∃ t k, Steps image s k k t ∧ k ≤ 26 ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      (t.pc = loc h.seek 150 ∨ (¬ full s = true ∧ t.pc = loc h.seek 24 ∧ Prepared t i)) := by
  obtain ⟨v,st,here,frame,keep⟩ := (site h).seek pc a.span
  have root0 : root s = false := by rw [root,a.frame,a.rootEq]; decide
  have tip0 : tip s = false := by rw [tip,a.kids]; decide
  simp only [seekCost,OwnerSeek.seekPC,root0,tip0,Bool.false_eq_true,if_false] at st here
  by_cases filled : full s = true
  · rw [if_pos filled] at st here
    exact ⟨_,_,st,by decide,keep,frame,.inl here⟩
  rw [if_neg filled] at st here
  have d := a.move keep frame
  have mode : TopSeek.batch v = true := by rw [TopSeek.batch,d.mode]; decide
  obtain ⟨z,go,atZ,kid⟩ := (site h).shared.join here d.span
  have choice := d.drawn kid
  have zFrame := kid.frame.trans ((if_pos (by simp [mode])).trans frame)
  by_cases pending : TopSeek.live v = true
  · simp only [joinCost,joinPC,pending,if_true] at go atZ
    have active := bne_iff_ne.mp (show (field v 28 != 0) = true from pending)
    have cur := d.cursor.resolve_left active
    exact ⟨_,_,st.trans go,by decide,keep.trans kid.toKept,zFrame,.inr ⟨filled,atZ,choice,
      by rw [kid.cursor]; exact cur.1,cur.2⟩⟩
  simp only [joinCost,joinPC,mode,if_neg pending,if_true] at go atZ
  obtain ⟨u,path,last,r,pos,_⟩ := (site h).batch_draw atZ choice.partner.span choice.source.span
  have same := (keep.trans kid.toKept).trans r.toKept
  by_cases finish : done z = true
  · rw [if_pos finish] at last path
    exact ⟨_,_,(st.trans go).trans path,by decide,same,r.frame.trans zFrame,.inl last⟩
  rw [if_neg finish] at last path
  exact ⟨_,_,(st.trans go).trans path,by decide,same,r.frame.trans zFrame,
    .inr ⟨filled,last,choice.resume r pos (Bool.eq_false_iff.mpr finish) d.bound⟩⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
