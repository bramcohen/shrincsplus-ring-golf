import SignOwnerPrefixDraw

namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open TopBatch (w read small)
set_option autoImplicit false

variable {s t u : MachineState} {h : Tree} {i : Nat} {p : Word}

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

theorem Prepared.disp (d : Prepared s i) :
    (displacement s).toNat = (i/2)*32 := by
  have := d.room
  rw [displacement,d.step,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem Prepared.current_span (d : Prepared s i) (test : long s = false) :
    TopHash.Span (current s) 32 := by
  have := d.room
  have ⟨lo,hi,al⟩ : Point (startAt s .x9) := d.source.start
  have up : (complete s .x9).toNat + 32 ≤ 2^24 := d.source.reserve
  rw [← show startAt s .x9 = TopSeek.first s (s.getReg .x9) from rfl] at lo hi al
  have disp := d.disp
  have eq : (current s).toNat = (startAt s .x9).toNat + (i/2)*32 := by
    rw [current,BitVec.toNat_add_of_lt (by omega),disp]
  simp only [long,BitVec.ult,Bool.not_eq_false',decide_eq_true_eq] at test
  constructor <;> try unfold MEMORY_BYTES
  all_goals omega

theorem Prepared.stop (d : Prepared s i) (mode : TopSeek.batch s = true)
    (test : long s = false) : Point (clipped s) ∧ (clipped s).toNat + 32 ≤ 2^24 := by
  rw [clipped,mode,test]
  by_cases inside : within s = true
  · rw [inside]
    change Point (TopSeek.limit s) ∧ (TopSeek.limit s).toNat + 32 ≤ 2^24
    have := d.room
    have ⟨lo,hi,al⟩ : Point (startAt s .x8) := d.partner.start
    have high : (complete s .x8).toNat + 32 ≤ 2^24 := d.partner.reserve
    simp only [within,BitVec.ult,decide_eq_true_eq] at inside
    have bit0 : (s.getReg .x14 <<< (5:Nat)).toNat = 0 ∨
        (s.getReg .x14 <<< (5:Nat)).toNat = 32 := by
      rcases d.bit with e|e <;> rw [e] <;> decide
    rw [← show startAt s .x8 = TopSeek.first s (s.getReg .x8) from rfl] at lo hi al
    have disp := d.disp
    have pos : (startAt s .x8 + displacement s).toNat =
        (startAt s .x8).toNat + (i/2)*32 := by
      rw [BitVec.toNat_add_of_lt (by omega),disp]
    have eq : (TopSeek.limit s).toNat =
        (startAt s .x8).toNat+(i/2)*32+(s.getReg .x14 <<< (5:Nat)).toNat := by
      rw [TopSeek.limit,BitVec.toNat_add_of_lt (by omega),pos]
    exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
  · rw [Bool.eq_false_iff.mpr inside]
    exact ⟨d.partner.stop,d.partner.reserve⟩

/-- A saved STEP or CUR is the only write performed between seek
and either advance or matched. -/
structure Change (s t : MachineState) : Prop where
  regs : RegsPreserved TopSeek.scratch s t
  frame : t.getReg .x4 = s.getReg .x4
  mem : ∀ x, x ≠ node+24 → t.getMem x = s.getMem x

theorem Change.prepend (c : Change t u) (k : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4) :
    Change s u :=
  ⟨k.regs.trans c.regs (fun _ e => e) (fun _ e => e),c.frame.trans ptr,
    fun x ne => (c.mem x ne).trans (congrFun k.mem x)⟩

theorem changed {v : Word} (ptr : s.getReg .x4 = node) (write : Write s t v) :
    Change s t := by
  refine ⟨write.regs,write.frame,?_⟩
  intro x ne
  exact write.keep _ (by rw [stateAddr,ptr]; exact ne)

inductive Decision (h : Tree) (i : Nat) (t : MachineState) : Prop where
  | advance (pc : t.pc = h.seek) (step : field t 24 = w (i+1)) (zero : field t 28 = 0)
  | pair (pc : t.pc = loc h.seek 90) (step : field t 24 = w i) (cursor : Point (field t 28))
      (left : TopHash.Span (t.getReg .x17) 16) (right : TopHash.Span (t.getReg .x18) 16)

private theorem halfStep (ptr : s.getReg .x4 = node) :
    field s 24 = (extractWord32 (s.getMem (node+24)) 0).zeroExtend 64 ∧
    field s 28 = (extractWord32 (s.getMem (node+24)) 1).zeroExtend 64 := by
  unfold field
  rw [ptr]
  exact ⟨rfl,rfl⟩

private theorem truncate (p : Word) (small : p.toNat < 2^32) :
    (p.truncate 32).zeroExtend 64 = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]

theorem advanced (ptr : s.getReg .x4 = node) (step : s.getReg .x13 = w i)
    (bound : i < 2^21) (write : Write s t (incWord s)) (pc : t.pc = h.seek) :
    Decision h i t := by
  have ⟨lo,hi⟩ := halfStep (write.frame.trans ptr)
  have e := write.stored
  rw [incWord,step,stateAddr,ptr,show w i + 1 = w (i+1) from bv_ofNat_add _ _] at e
  rw [e,(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).1,
    truncate _ (by rw [small (by omega)]; omega)] at lo
  rw [e,(WordMem.extractWord32_replaceWord32_same _ _).2] at hi
  exact .advance pc lo hi

theorem paired {q : Word} (ptr : s.getReg .x4 = node) (step : field s 24 = w i)
    (write : Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 (q.truncate 32)))
    (pc : t.pc = loc h.seek 90) (next : Point q)
    (left : TopHash.Span (t.getReg .x17) 16) (right : TopHash.Span (t.getReg .x18) 16) :
    Decision h i t := by
  have ⟨lo,hi⟩ := halfStep (write.frame.trans ptr)
  have e := write.stored
  rw [stateAddr,ptr] at e
  rw [e,(WordMem.extractWord32_replaceWord32_other _ _).2,← (halfStep ptr).1] at lo
  rw [e,(WordMem.extractWord32_replaceWord32_same _ _).2,truncate _ (by have := next.hi; omega)] at hi
  exact .pair pc (lo.trans step) (hi.symm ▸ next) left right

theorem field_kept (k : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4) (j : Nat) :
    field t j = field s j := by
  unfold field word MachineState.getMem
  rw [ptr,k.mem]

private theorem at_end (pc : s.pc = loc h.seek 39) (a : RowState s i)
    (smallStep : i < 2^21) (step : s.getReg .x13 = w i)
    (pastEnd : (s.getReg .x22).toNat < (s.getReg .x16).toNat) :
    ∃ t, Steps image s 5 5 t ∧ Change s t ∧ Decision h i t := by
  obtain ⟨v,test,now,keep⟩ := (site h).shared.exhaust pc
    (by simp [past,BitVec.ult,Nat.not_lt.mpr pastEnd.le])
  obtain ⟨t,st,next,write,_⟩ := (site h).shared.advance now (by rw [keep.frame]; exact a.span)
  have ptr := keep.frame.trans a.frame
  exact ⟨_,test.trans st,(changed ptr write).prepend keep.toKept keep.frame,
    advanced ptr (keep.step.trans step) smallStep write next⟩

private theorem partners (pc : s.pc = loc h.seek 39) (a : RowState s i)
    (smallStep : i < 2^21) (step : s.getReg .x13 = w i)
    (pick : TopHash.Span (s.getReg .x20) 32)
    (cur : Point (s.getReg .x16)) (stop : Point (s.getReg .x22) ∧ (s.getReg .x22).toNat+32 ≤ 2^24) :
    ∃ t k, Steps image s k k t ∧ k ≤ 2^21+5 ∧ Change s t ∧ Decision h i t := by
  by_cases pastEnd : (s.getReg .x22).toNat < (s.getReg .x16).toNat
  · obtain ⟨t,st,c,res⟩ := at_end pc a smallStep step pastEnd
    exact ⟨t,_,st,by decide,c,res⟩
  let n := ((s.getReg .x22).toNat - (s.getReg .x16).toNat + 31)/32
  obtain ⟨lo,lim,al⟩ := cur
  have reserve := stop.2
  have upper : (s.getReg .x16).toNat + 32*n ≤ 2^24 := by unfold n; omega
  have eq (j : Nat) (le : j ≤ n) : (slot s j).toNat = (s.getReg .x16).toNat+32*j := by
    rw [slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (j : Nat) (lt : j < n) : Present s j := by
    simp only [Present,Span,MEMORY_BYTES,eq j lt.le,BitVec.ult,decide_eq_true_eq]
    unfold n at lt
    omega
  by_cases matchAt : ∃ j < n, s.getReg .x21 = label s (slot s j)
  case neg =>
    have miss : Skipped s n := fun j lt => ⟨present j lt,fun e => matchAt ⟨j,lt,e⟩⟩
    have past : (slot s n).ult (s.getReg .x22) = false := by
      rw [BitVec.ult,eq n le_rfl,decide_eq_false_iff_not]
      unfold n; omega
    obtain ⟨t,st,next,write,_⟩ := (site h).shared.exhausted_range pc a.span miss past
    exact ⟨t,_,st,by omega,changed a.frame write,advanced a.frame step smallStep write next⟩
  let j := Nat.find matchAt
  have hit : j < n ∧ s.getReg .x21 = label s (slot s j) := Nat.find_spec matchAt
  have skip : Skipped s j := fun k lt => ⟨present k (lt_trans lt hit.1),
    fun e => Nat.find_min matchAt lt ⟨lt_trans lt hit.1,e⟩⟩
  obtain ⟨t,st,next,write,left,right⟩ :=
    (site h).shared.found (site h).matched pc a.span skip (present j hit.1) hit.2
  refine ⟨t,_,st,by omega,?_⟩
  have slotEq := eq j hit.1.le
  have mark : Point (slot s j + 32) := by
    have inc : (slot s j + 32).toNat = (slot s j).toNat + 32 := by
      rw [BitVec.toNat_add,show (32:Word).toNat = 32 from rfl,Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega
  have p : TopHash.Span (slot s j) 16 := ⟨by omega,by unfold MEMORY_BYTES; omega,by omega⟩
  have d : TopHash.Span (s.getReg .x20) 16 :=
    ⟨pick.lo,by have := pick.hi; omega,pick.align⟩
  refine ⟨changed a.frame write,paired a.frame a.step write next mark ?_ ?_⟩
  · rw [left]; split <;> assumption
  · rw [right]; split <;> assumption

theorem range (pc : s.pc = loc h.seek 24) (a : RowState s i) (d : Prepared s i) :
    ∃ t k, Steps image s k k t ∧ k ≤ 2^21+20 ∧ Change s t ∧ Decision h i t := by
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,a.mode]; decide
  obtain ⟨v,st,next,info⟩ := (site h).shared.range pc d.partner.span d.source.span
  have mv := info.toRow.toKept
  have av := a.move mv info.frame
  have step := info.step.trans d.step
  by_cases big : long s = true
  · simp only [rowCost,rowPC,mode,big,Bool.true_and,if_true] at st next
    obtain ⟨t,path,back,write,_⟩ := (site h).shared.advance next av.span
    exact ⟨_,_,st.trans path,by decide,(changed av.frame write).prepend mv info.frame,
      advanced av.frame step d.room write back⟩
  have short := Bool.eq_false_iff.mpr big
  have time : rowCost s ≤ 14 := by unfold rowCost; split_ifs <;> decide
  simp only [rowPC,mode,short,Bool.true_and,Bool.false_eq_true,if_false] at next
  have room : TopHash.Span (v.getReg .x20) 32 := by rw [info.drawPtr]; exact d.current_span short
  obtain ⟨u,run,seek,keep,frame,stepEq,_,cur,ptr,_,stop⟩ :=
    (site h).shared.scan next ⟨room.align,room.hi⟩
  obtain ⟨t,c,path,bnd,move,exit⟩ := partners seek (av.move keep frame) d.room (stepEq.trans step)
    (by rw [ptr]; exact room) (by rw [cur,info.cursor]; exact d.cursor)
    (by rw [stop,info.stop]; exact d.stop mode short)
  exact ⟨t,_,(st.trans run).trans path,by omega,
    (move.prepend keep frame).prepend mv info.frame,exit⟩

/-- One complete mode-1 half-step, including the capacity check.
The only possible write is the saved STEP and CUR doubleword. -/
theorem turn (pc : s.pc = h.seek) (a : RowState s i) :
    ∃ t k, Steps image s k k t ∧ k ≤ 2^21+46 ∧
      ((t.pc = loc h.seek 150 ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4) ∨
       (¬ full s = true ∧ i < 2^21 ∧ Change s t ∧ Decision h i t)) := by
  obtain ⟨u,k,st,limit,keep,frame,full|⟨space,next,ready⟩⟩ := prepare pc a
  · exact ⟨u,k,st,by omega,.inl ⟨full,keep,frame⟩⟩
  obtain ⟨t,d,path,cap,f,res⟩ := range next (a.move keep frame) ready
  exact ⟨t,_,st.trans path,by omega,.inr ⟨space,ready.room,f.prepend keep frame,res⟩⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
