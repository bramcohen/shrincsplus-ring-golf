import SignRouteTipSaved
import TopSeekZero
import SignLowerTipIndex

/-! Return the first inserted tip to its parent. Its first draw has
no partners. The next draw descends to the adjacent tip. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut seekPC tipPC w Header Descent)
open TopSeek (word field Span Kept AfterZero word_eq_getWord32)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z y : MachineState} {h : Hash} {a : BitVec 256}

def parentPtr (l : Layer) := addr (cut l / 2)
def siblingPtr (l : Layer) := addr (cut l + 1)

theorem Saved.draw (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ y, Steps image z 21 21 y ∧ y.pc = seekPC l ∧ AfterZero (parentPtr l) z y := by
  have ptr := (saved.regs .x4 (by decide)).trans out.node
  have lo := (head_span l).1
  have mode := (saved.regs .x7 (by decide)).trans out.batch
  have parent : field z 20 = parentPtr l := by
    rw [field,ptr,word]
    have keep := saved.mem (addr (cut l) + 16) (by cases l <;> decide)
      (.inl (lt_of_lt_of_le (by cases l <;> decide) lo))
    rw [show alignToDword (BitVec.ofNat 64 20) = 16 from rfl,keep]
    have p := (out.firstSlot init).parent
    rw [TopHash.parent,out.node] at p
    exact p
  have step : word z (parentPtr l) 24 = 0 := by
    have f := init.ready.read (cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
    have keep := saved.mem (parentPtr l + 24) (by cases l <;> decide)
      (.inl (lt_of_lt_of_le (by cases l <;> decide) lo))
    have old : word z (parentPtr l) 24 = word s (parentPtr l) 24 := by
      rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
        keep,out.mem _ (by unfold Away; cases l <;> decide)]
    rw [old,word_eq_getWord32 (by cases l <;> decide)]
    exact (congrArg (BitVec.zeroExtend 64) f.step).trans rfl
  have start : word z (z.getReg .x4) 0 = headSlot l := by
    rw [word,ptr,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact saved.start
  apply (LowerFrames.site l).shared.zero_draw saved.pc mode parent step
  · rw [ptr]; unfold Span; cases l <;> decide
  · unfold Span; cases l <;> decide
  · rw [ptr]; unfold Span; cases l <;> decide
  · rw [start]
    exact ⟨(head_span l).2.2,le_trans (Nat.add_le_add_right (head_span l).2.1 32) (by decide)⟩

private theorem read_back (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (draw : AfterZero (parentPtr l) z y)
    (p : Word) (pick : p = parentPtr l ∨ p = siblingPtr l)
    (off : Nat) (ho : off ∈ [4,8,16]) : word y p off = word s p off := by
  let q := p + alignToDword (BitVec.ofNat 64 off)
  have range : q ≠ parentPtr l + 24 ∧ q ≠ addr (cut l) ∧
      0x2060 ≤ q.toNat ∧ q.toNat < 0xc0000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases pick with rfl|rfl <;> rcases ho with rfl|rfl|rfl <;> cases l <;> decide
  obtain ⟨step,node,lo,hi⟩ := range
  have old := (draw.keep q step).trans ((saved.mem _ node
    (.inl (lt_of_lt_of_le hi (head_span l).1))).trans (out.mem _ (.inr lo)))
  unfold q at old
  rw [word,word,old]

theorem Saved.sibling (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ y v, Steps image z 45 45 v ∧ AfterZero (parentPtr l) z y ∧ Kept y v ∧
      v.pc = tipPC l ∧ v.getReg .x4 = siblingPtr l := by
  obtain ⟨y,run,pc,draw⟩ := saved.draw out init
  have root := (draw.regs .x6 (by decide)).trans ((saved.regs _ (by decide)).trans out.root)
  have header : Header y (parentPtr l) (addr (cut l)) :=
    Header.installed init.ready (j := cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
      (by cases l <;> rfl) (read_back saved out draw _ (.inl rfl))
  have right : Header y (siblingPtr l) 0 :=
    Header.installed init.ready (j := cut l + 1) (by cases l <;> decide) (by cases l <;> decide)
      (by cases l <;> rfl) (read_back saved out draw _ (.inr rfl))
  have path : Descent y (parentPtr l) 1 (siblingPtr l) :=
    .draw (by rw [root]; cases l <;> decide) header (by cases l <;> decide) draw.cursor
      (y := siblingPtr l) (by rw [draw.step]; cases l <;> rfl)
      (.tip (by rw [root]; cases l <;> decide) right)
  obtain ⟨v,lower,tip,node,kept⟩ := path.run pc draw.frame draw.mode
  exact ⟨y,v,run.trans lower,draw,kept,tip,node⟩

/-- Only the parent STEP/CUR doubleword changes between the record
insertion and the tip handler. In particular the first entry survives. -/
structure Second (l : Layer) (z v : MachineState) : Prop where
  pc : v.pc = tipPC l
  node : v.getReg .x4 = siblingPtr l
  step : word v (parentPtr l) 24 = 1
  cursor : word v (parentPtr l) 28 = 0
  triple : word v (siblingPtr l) 40 = 0x80048
  tag : v.getMem (siblingPtr l + 32) = LowerFrames.choose l 0x10100 0x11100 0x12100
  empty : word v (siblingPtr l) 4 = word v (siblingPtr l) 0
  regs : RegsPreserved TopSeek.scratch z v
  mem : ∀ q, q ≠ parentPtr l + 24 → v.getMem q = z.getMem q

private theorem second_leaf (l : Layer) :
    LowerFrames.leaf l (cut l + 1) (LowerFrames.origin l (cut l + 1)) = 1 := by
  rw [LowerFrames.leaf_index (by cases l <;> decide) (by cases l <;> decide)]
  cases l <;> rfl

theorem Saved.next (saved : Saved l (firstAnswer l h u) t z)
    (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ v, Steps image z 45 45 v ∧ Second l z v := by
  obtain ⟨y,v,path,draw,keep,pc,ptr⟩ := saved.sibling out init
  have mem (q : Word) (ne : q ≠ parentPtr l + 24) : v.getMem q = z.getMem q :=
    (congrFun keep.mem q).trans (draw.keep q ne)
  have f := init.ready.read (cut l + 1) (by cases l <;> decide) (by cases l <;> decide)
  have tip : LowerFrames.count l / 2 ≤ cut l + 1 := by cases l <;> decide
  have same (d : Word) (hd : d ∈ [0,32,40]) :
      v.getMem (siblingPtr l + d) = s.getMem (siblingPtr l + d) := by
    let q := siblingPtr l + d
    have facts : q ≠ parentPtr l + 24 ∧ q ≠ addr (cut l) ∧ 0x2060 ≤ q.toNat ∧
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

theorem Second.transfer {v : MachineState} (a : Second l z v) : Transfer z v := by
  refine ⟨a.regs _ (by decide),a.mem _ (by cases l <;> decide),
    a.mem _ (by cases l <;> decide),?_⟩
  intro x safe
  exact a.mem x (by rintro rfl; unfold Safe at safe; cases l <;> exact absurd safe (by decide))

theorem second_tip (h : Hash) (init : Initial l r u s) :
    ∃ t z v, Run h s v (blocks l) ∧ Landed h l u s t ∧
      Saved l (firstAnswer l h u) t z ∧ Second l z v := by
  obtain ⟨t,z,run,out,saved⟩ := first_saved h init
  obtain ⟨v,step,next⟩ := saved.next out init
  exact ⟨t,z,v,run.trans (.steps step),out,saved,next⟩

#print axioms Saved.next
#print axioms Second.transfer
#print axioms second_tip

open Uniform2752.Digest (Place)
variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

/-- Require the initial search continuation only at the second tip.
The invariant for a later declined offer is unchanged. -/
def AtSecond (h : Hash) (l : Layer) (s : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (v : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u w t z, L u ∧ Initial l s u w ∧ Landed h l u w t ∧
    Saved l (firstAnswer l h u) t z ∧ Second l z v) ∨ I v k

theorem include_second (later : Search h p l (AtSecond h l s L price I)) :
    Search h p l (AfterSave h l s L price (AtSecond h l s L price I)) := by
  intro z budget entry env
  rcases entry with ⟨rfl,u,w,t,loaded,init,out,saved⟩|resume
  · obtain ⟨v,step,arrive⟩ := saved.next out init
    have initial : AtSecond h l s L budget I v budget :=
      .inl ⟨rfl,u,w,t,z,loaded,init,out,saved,arrive⟩
    have f := arrive.transfer
    obtain ⟨x,k,m,walk,lim,g,stop,next⟩ := later v budget initial (f.env env)
    exact ⟨x,0+k,m,Run.trans (.steps step) walk,by omega,
      ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩,
      stop,fun y again => .inr (next y again)⟩
  · obtain ⟨x,k,m,walk,lim,tr,stop,next⟩ := later z budget resume env
    exact ⟨x,k,m,walk,lim,tr,stop,fun y again => .inr (next y again)⟩

theorem piece_second {budget : Nat} (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l s L leafPrice)
    (later : Search h p l (AtSecond h l s L price I))
    (fits : leafPrice + blocks l + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l s) s budget :=
  piece_after_save req ok covers tab leaves (include_second later) fits

#print axioms piece_second

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
