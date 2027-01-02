import HT3MatchedFields2752

/-! In batch mode the newly stored pair must be appended to the same
output list whose cursor was visible before the packet was formed. -/

namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open TopCombine (loc)
open TopHash
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {im : Image} {b : Word} {s t u : MachineState} {m n : Nat} {a : BitVec 256}

theorem Inserted.field (out : Inserted b s t a n m) (h : Table s n m)
    (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
    t.getMem (s.getReg .x4 + d) = s.getMem (s.getReg .x4 + d) := by
  obtain ⟨u,f,done⟩ := out.scan
  obtain ⟨v,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have upper := h.space.dest.hi
  have frame := h.space.nodeFrame.lo
  have sep := h.before
  have count := h.count
  have small : MEMORY_BYTES < 2^64 := by decide
  have d24 : (24 : Word).toNat = 24 := rfl
  have addr : (s.getReg .x4+d).toNat = (s.getReg .x4).toNat+d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have diff (q : Word) (ge : (start s).toNat ≤ q.toNat) (le : q.toNat ≤ (slot s).toNat) :
      s.getReg .x4 + d ≠ q + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  rw [mem _ (by rw [f.frame]; intro eq; rw [eq] at addr; omega)]
  have orig : u.getMem (s.getReg .x4 + d) = s.getMem (s.getReg .x4 + d) := by
    rw [e.mem _ (.inl (by rw [pos]; omega)),data.mem _ (.inr (by omega))]
  rcases result with ⟨_,_,same⟩ | ⟨i,lt,_,_,_,mark⟩
  · rw [same,orig]
  · have oldPos := f.layout.slot_bound lt
    rw [f.cursor] at oldPos
    rw [mark,f.record,if_neg (diff _ (by omega) le_rfl),if_neg (diff _ (by omega) (by omega)),orig]

theorem Inserted.cursors (out : Inserted b s t a n m) (h : Table s n m) :
    TopCombine.used t = TopCombine.used s ∧ TopCombine.stop t = TopCombine.stop s := by
  have al := h.space.nodeFrame.align
  have frame := out.regs .x4 (by decide)
  constructor
  · rw [TopCombine.used,TopCombine.used,frame]
    change (t.getWord32 (s.getReg .x4 + BitVec.ofNat 64 52)).zeroExtend 64 =
      (s.getWord32 (s.getReg .x4 + BitVec.ofNat 64 52)).zeroExtend 64
    rw [← TopSeek.word_eq_getWord32 al,← TopSeek.word_eq_getWord32 al,
      TopSeek.word,TopSeek.word,out.field h _ (by decide) (by decide)]
  · rw [TopCombine.stop,TopCombine.stop,frame]
    change (t.getWord32 (s.getReg .x4 + BitVec.ofNat 64 56)).zeroExtend 64 =
      (s.getWord32 (s.getReg .x4 + BitVec.ofNat 64 56)).zeroExtend 64
    rw [← TopSeek.word_eq_getWord32 al,← TopSeek.word_eq_getWord32 al,
      TopSeek.word,TopSeek.word,out.field h _ (by decide) (by decide)]

def writeCost (s : MachineState) := if TopCombine.moreSpace s then 6 else 7

structure Appended (b : Word) (s t : MachineState) (a : BitVec 256) (n m : Nat) : Prop where
  pc : t.pc = loc b (if TopCombine.moreSpace s then 324 else 351)
  regs : RegsPreserved changed s t
  cursor : t.getReg .x9 = TopCombine.used s + 4
  stop : t.getReg .x8 = TopCombine.stop s
  stored : t.getWord32 (TopCombine.used s) = (slot s).truncate 32
  used : t.getWord32 (s.getReg .x4+52) = (TopCombine.used s+4).truncate 32
  prior : ∃ u, Inserted b s u a n m ∧ RegsPreserved [.x8,.x9] u t ∧ TopCombine.Saved u t (slot s)

/-- One block suffices from matched through use, even on a twin hit. -/
theorem batch (c : Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (h : Table s n m) (mode : s.getReg .x7 = 2) (room : TopCombine.Room s) :
    SimRun im s (hQuery (packet (pairWords s))) (43 + (7*n+8) + writeCost s)
      (fun t a cost => Appended b s t a n m ∧
        ∃ k ≤ 7*n+8, cost = ⟨43+k+writeCost s,190+k+writeCost s,1,1⟩) := by
  refine SimRun.then_steps_var (run c pc pair h) ?_
  rintro u a _ ⟨out,k,le,rfl⟩ _
  obtain ⟨used,stop⟩ := out.cursors h
  have frame := out.regs .x4 (by decide)
  have more : TopCombine.moreSpace u = TopCombine.moreSpace s := by
    rw [TopCombine.moreSpace,used,stop]; rfl
  have valid : TopCombine.Room u :=
    ⟨by rw [frame]; exact room.frame,by rw [used]; exact room.out,
      by rw [frame,used]; exact room.separate⟩
  have here : u.pc = loc b 342 := by rw [out.pc,mode,destination]; rfl
  obtain ⟨t,st,next,regs,save,x9,x8⟩ := TopCombine.reuse c.batch.combine here valid
  rw [more] at st next
  rw [out.record] at save
  have ptr := save.ptr
  have cur := save.cursor
  rw [used] at ptr x9
  rw [frame,used] at cur
  rw [stop] at x8
  exact ⟨_,_,t,le_rfl,st,⟨next,out.regs.trans regs (fun _ e => e) (by decide),
    x9,x8,ptr,cur,u,out,regs,save⟩,k,le,rfl⟩

#print axioms Inserted.cursors
#print axioms batch
end Alias29.U2752.HT3.Matched
