import HT3PendingDraw2752

/-! Walk the clipped partner range. Each outcome either increases
STEP and clears CUR, or saves the next aligned cursor and supplies a
readable pair at the nonroot matched handler. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}

def Act (b : Word) (i : Nat) (t : MachineState) :=
  (t.pc = loc b 141 ∧ step t = i+1) ∨
  (t.pc = loc b 240 ∧ step t = i ∧ TopHash.PairReady t)

structure Change (b ra : Word) (z : Counts) (n i : Nat) (t : MachineState) : Prop where
  two : AtTwo t ra z n
  data : Ready t
  act : Act b i t

theorem advanced (v : AtTwo s ra z n) (a : Ready s) (index : s.getReg .x13 = w (step s))
    (lt : step s < 2984) (pc : t.pc = loc b 141) (e : TopSeek.Write s t (TopSeek.incWord s)) :
    Change b ra z n (step s) t := by
  obtain ⟨two,arrays,next,empty⟩ := written v a e
  rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2] at empty
  rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).1,index,
    show w (step s) + 1 = w (step s+1) from bv_ofNat_add _ _,
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,small (by omega),
    Nat.mod_eq_of_lt (by omega)] at next
  exact ⟨two,⟨arrays,by omega,.inl empty⟩,.inl ⟨pc,next⟩⟩

theorem matched (v : AtTwo s ra z n) (a : Ready s) (lt : step s < 2984)
    (draw : TopHash.Span (s.getReg .x20) 16) (ptr : Address (s.getReg .x16).toNat)
    (fit : (s.getReg .x16).toNat + 32*i + 32 ≤ 2^24)
    (pc : t.pc = TopSeek.loc (loc b 141) 99)
    (e : TopSeek.Write s t (replaceWord32 (s.getMem (TopSeek.stateAddr s)) 1
      ((TopSeek.slot s i + 32).truncate 32)))
    (l : t.getReg .x17 = if s.getReg .x14 != 0 then TopSeek.slot s i else s.getReg .x20)
    (r : t.getReg .x18 = if s.getReg .x14 != 0 then s.getReg .x20 else TopSeek.slot s i) :
    Change b ra z n (step s) t := by
  obtain ⟨two,arrays,next,pos⟩ := written v a e
  have addr : TopSeek.stateAddr s = 0x92098 := by rw [TopSeek.stateAddr,v.frame]; rfl
  rw [(WordMem.extractWord32_replaceWord32_other _ _).2,addr] at next
  change step t = step s at next
  have slot : (TopSeek.slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i<2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [(WordMem.extractWord32_replaceWord32_same _ _).2,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_add,slot,show (32 : Word).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : (s.getReg .x16).toNat + 32*i + 32 < 2^64),
    Nat.mod_eq_of_lt (by omega)] at pos
  unfold Address at ptr
  have partner : TopHash.Span (TopSeek.slot s i) 16 := by
    constructor <;> rw [slot] <;> try unfold MEMORY_BYTES
    all_goals omega
  refine ⟨two,⟨arrays,by omega,.inr ⟨by omega,by unfold Address; omega⟩⟩,
    .inr ⟨?_,next,two.control.ports,by rw [two.frame,two.control.root]; decide,?_,?_,?_⟩⟩
  · rw [pc,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  · rw [two.frame]; constructor <;> decide
  · rw [l]; split <;> assumption
  · rw [r]; split <;> assumption

theorem partners (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 39)
    (v : AtTwo s ra z n) (a : Ready s) (index : s.getReg .x13 = w (step s))
    (lt : step s < 2984) (draw : TopHash.Span (s.getReg .x20) 16)
    (ptr : Address (s.getReg .x16).toNat) (stop : Address (s.getReg .x22).toNat) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2097157 ∧ Change b ra z n (step s) t := by
  have span : TopSeek.Span (s.getReg .x4) 64 := by rw [v.frame]; unfold TopSeek.Span; decide
  unfold Address at ptr stop
  by_cases past : (s.getReg .x22).toNat ≤ (s.getReg .x16).toNat
  · have done : (TopSeek.slot s 0).ult (s.getReg .x22) = false := by
      rw [TopSeek.slot,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,
        BitVec.ult,decide_eq_false (Nat.not_lt.mpr past)]
    obtain ⟨t,x,next,e,_⟩ := TopSeek.exhausted_range code.scan pc span
      (fun i hi => by omega) done
    exact ⟨t,_,x,by decide,advanced v a index lt next e⟩
  let count := ((s.getReg .x22).toNat - (s.getReg .x16).toNat)/32
  have eq : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*count := by unfold count; omega
  obtain ⟨t,k,st,bound,result⟩ := TopSeek.partners code.scan pc span count
    ⟨by omega,by unfold MEMORY_BYTES; omega⟩ eq
  refine ⟨t,k,st,by omega,?_⟩
  rcases result with ⟨_,next,e⟩|⟨i,hi,_,_,next,e,l,r⟩
  · exact advanced v a index lt next e
  · exact matched (i := i) v a lt draw ptr (by omega) next e l r

theorem Row.safe (r : Row s) (a : Ready s) (mode : TopSeek.batch s = true)
    (valid : TopSeek.long s = false) :
    TopHash.Span (TopSeek.current s) 32 ∧ Address (TopSeek.clipped s).toNat := by
  obtain ⟨start,stop⟩ := kid.words a _ r.draw
  obtain ⟨other,limit⟩ := kid.words a _ r.other
  unfold Address at start stop other limit
  have lt := r.bound
  have dist : (TopSeek.displacement s).toNat = step s/2*32 := by
    rw [TopSeek.displacement,r.index,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have side : (s.getReg .x14 <<< (5 : Nat)).toNat = 0 ∨
      (s.getReg .x14 <<< (5 : Nat)).toNat = 32 := by
    rcases r.side with h|h <;> rw [h] <;> decide
  have here : (TopSeek.current s).toNat = (TopSeek.startAt s .x9).toNat + step s/2*32 := by
    rw [TopSeek.current,BitVec.toNat_add_of_lt (by omega),dist]
  have endEq : (TopSeek.limit s).toNat =
      (TopSeek.startAt s .x8).toNat + step s/2*32 + (s.getReg .x14 <<< (5 : Nat)).toNat := by
    have first : (TopSeek.startAt s .x8 + TopSeek.displacement s).toNat =
        (TopSeek.startAt s .x8).toNat + step s/2*32 := by
      rw [BitVec.toNat_add_of_lt (by omega),dist]
    rw [TopSeek.limit,BitVec.toNat_add_of_lt (by omega),first]
  have okLong := valid
  rw [TopSeek.long,BitVec.ult,Bool.not_eq_false',decide_eq_true_eq] at valid
  constructor
  · constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  · rw [TopSeek.clipped,mode,okLong]
    by_cases inside : TopSeek.within s = true
    · simp only [inside,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_eq_true,if_false]
      rw [TopSeek.within,BitVec.ult,decide_eq_true_eq] at inside
      unfold Address; omega
    · rw [if_pos (by simp [Bool.eq_false_iff.mpr inside])]; exact limit

theorem row (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 24)
    (v : AtTwo s ra z n) (a : Ready s) (r : Row s) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2097172 ∧ Change b ra z n (step s) t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.range code.scan pc r.other.span r.draw.span
  have bound : TopSeek.rowCost s ≤ 14 := by unfold TopSeek.rowCost; split_ifs <;> decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have f := v.move e.toKept e.frame
  have d := a.move e.toKept
  have ne : step u = step s := read_congr e.mem _
  have idx := e.step.trans (r.index.trans (congrArg w ne.symm))
  have lt : step u < 2984 := ne.symm ▸ r.bound
  rw [TopSeek.rowPC,mode,Bool.true_and] at here
  by_cases big : TopSeek.long s = true
  · rw [if_pos big] at here
    obtain ⟨t,y,pc',out,_⟩ := TopSeek.advance code.scan here
      (by rw [f.frame]; unfold TopSeek.Span; decide)
    exact ⟨_,_,x.trans y,by omega,ne ▸ advanced f d idx lt pc' out⟩
  rw [if_neg big] at here
  obtain ⟨draw,stop⟩ := r.safe a mode (Bool.eq_false_iff.mpr big)
  obtain ⟨q,y,atScan,kp,fr,ix,_,ptr,dr,_,endEq⟩ := TopSeek.scan code.scan here
    (by rw [e.drawPtr]; exact ⟨draw.align,draw.hi⟩)
  have eq : step q = step s := read_congr (kp.mem.trans e.mem) _
  have span : TopHash.Span (q.getReg .x20) 16 := by
    rw [dr,e.drawPtr]
    have := draw.hi
    exact ⟨draw.lo,by omega,draw.align⟩
  obtain ⟨t,k,st,le,post⟩ := partners code atScan (f.move kp fr) (d.move kp)
    (ix.trans (e.step.trans (r.index.trans (congrArg w eq.symm)))) (eq.symm ▸ r.bound)
    span (by rw [ptr,e.cursor]; exact r.ptr) (by rw [endEq,e.stop]; exact stop)
  exact ⟨_,_,(x.trans y).trans st,by omega,eq ▸ post⟩

#print axioms advanced
#print axioms matched
#print axioms partners
#print axioms row
end Alias29.U2752.HT3.PendingRead

/-! A matched pair fills one frame-2 record and returns to the same
seek with the saved partner cursor unchanged. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}
open TopHash (start slot)

theorem table (v : AtTwo s ra z n) :
    Matched.Table s z.k 524288 ∧ TopHash.start s = w 0xc0000 ∧
    TopHash.slot s = w (0xc0000+32*z.k) := by
  have f : s.getReg .x4 = w 0x92080 := v.frame
  have first : start s = w 0xc0000 := (Loop.startRead _ _ (by decide) (by decide) f).trans
    (congrArg w v.headers.start2)
  have pos : slot s = w (0xc0000+32*z.k) := (Loop.endRead _ _ (by decide) (by decide) f).trans
    (congrArg w v.pending.count)
  have par : TopHash.parent s = 0x92040 := by
    rw [TopHash.parent,v.frame]
    exact (Loop.field s 0x92080 (by decide) (by decide) 20).trans (congrArg w v.headers.parent2)
  have md : TopHash.modulus s = Uniform2752.JoinLabel.divisor 524288 := by
    rw [TopHash.modulus,par]
    exact (Loop.field s 0x92040 (by decide) (by decide) 12).trans (congrArg w v.headers.modulus)
  have := z.left
  refine ⟨⟨?_,by rw [v.frame,first]; decide,by rw [first]; decide,?_,z.leftSpace.fit,md⟩,first,pos⟩
  · constructor
    · rw [v.frame]; constructor <;> decide
    · rw [par]; constructor <;> decide
    · rw [pos]; constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
      all_goals omega
    · rw [v.frame,pos,small (by omega)]
      change 0x92080+64 ≤ _
      omega
    · rw [par,pos,small (by omega)]
      change 0x92040+64 ≤ _
      omega
  · rw [first,pos,small (by decide),small (by omega)]

variable {m : Nat} {a : BitVec 256}

theorem insertion_keeps (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (q : Word) (pkt : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) (row : q ≠ s.getReg .x4)
    (away : q.toNat < (start s).toNat ∨ (slot s).toNat+32 ≤ q.toNat) :
    t.getMem q = s.getMem q :=
  Loop.ins_keep_mem h out q pkt row away

theorem preservation (v : AtTwo s ra z n) (out : Matched.Inserted b s t a z.k 524288) :
    Mem s t ∧ read t 0x92084 = 0xc0000+32*(z.k+1) ∧
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ step t = step s ∧ cur t = cur s := by
  obtain ⟨h,first,pos⟩ := table v
  have := z.left
  have frame : t.getReg .x4 = 0x92080 := (out.regs _ (by decide)).trans v.frame
  have kept : t.getMem 0x92098 = s.getMem 0x92098 := by
    have x := out.field h 24 (by decide) (by decide)
    rw [v.frame] at x
    exact x
  have hi : (slot s).toNat = 0xc0000+32*z.k := by rw [pos,small (by omega)]
  have lo : (start s).toNat = 0xc0000 := by rw [first]; rfl
  refine ⟨?_,?_,insertion_keeps h out _ (by decide) (by rw [v.frame]; decide)
    (.inl (by rw [lo]; decide)),?_,?_⟩
  · intro q p al top diff _ _ region
    by_cases eq : q = 0x92080
    · subst q
      have h0 := out.startEq
      rw [start,start,frame,v.frame] at h0
      have ext32 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
        rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
      rw [← BitVec.toNat_inj,ext32,ext32] at h0
      exact h0
    have addr : (alignToDword (w q)).toNat = q-q%8 := by
      rw [alignToDword_toNat,small (by omega)]
    have away : alignToDword (w q) ≠ s.getReg .x4 := by
      intro same
      rw [same,v.frame] at addr
      change 0x92080 = _ at addr
      omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
      insertion_keeps h out _ (by omega) away (by omega)]
  · have h1 := out.endEq
    rw [hi,slot,frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at h1
    change read t 0x92084 = _ at h1
    omega
  · change (extractWord32 (t.getMem 0x92098) 0).toNat = _
    rw [kept]; rfl
  · change (extractWord32 (t.getMem 0x92098) 1).toNat = _
    rw [kept]; rfl

theorem inserted (v : AtTwo s ra z n) (d : Ready s) (room : z.k < 7183)
    (out : Matched.Inserted b s t a z.k 524288) :
    t.pc = loc b 141 ∧ AtTwo t ra (bump z room) n ∧ Ready t ∧ step t = step s := by
  obtain ⟨mem,count,link,eq,ptr⟩ := preservation v out
  have regs : ∀ r ∈ Before.stable, r ∉ Matched.changed := by decide
  refine ⟨by rw [out.pc,v.mode,Matched.destination]; rfl,
    mem.next v rfl rfl count (fun r hr => out.regs r (regs r hr)) link
      (out.regs _ (by decide)) (out.regs _ (by decide)),
    ⟨mem.arrays d.toArrays,eq.symm ▸ d.smallStep,by rw [eq,ptr]; exact d.cursor⟩,eq⟩

#print axioms table
#print axioms insertion_keeps
#print axioms preservation
#print axioms inserted
end Alias29.U2752.HT3.PendingRead
