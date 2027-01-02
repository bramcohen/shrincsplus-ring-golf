import HT3LaunchRightStore2752

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
section
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u : MachineState}

structure RightDraw (s v : MachineState) : Prop where
  frame : v.getReg .x4 = addr 256
  mode : v.getReg .x7 = 0
  drawn : v.getReg .x9 = addr 513
  other : v.getReg .x8 = addr 512
  step : v.getReg .x13 = 1
  side : v.getReg .x14 = 1
  cursor : v.getReg .x16 = word s (addr 512) 0
  start : word v (addr 513) 0 = 0x4bbcb8
  sibling : word v (addr 512) 0 = word s (addr 512) 0
  left : label v 0x4bbb50 = 0
  right : label v 0x4bbcb8 = 0
  keep : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → v.getMem p = s.getMem p

private theorem clear {x : BitVec 32} (zero : x.toNat = 0) : x.zeroExtend 64 = 0 := by
  rw [BitVec.eq_of_toNat_eq zero]; rfl

structure PairKept (s t : MachineState) : Prop where
  regs : ∀ r ∈ FirstEntry.persistent, t.getReg r = s.getReg r
  mem : ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → t.getMem p = s.getMem p

structure BeforeInsert (s t : MachineState) : Prop where
  stack : t.getReg .x2 = s.getReg .x2
  tree : t.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ r ∈ FirstEntry.persistent, t.getReg r = s.getReg r
  mem : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 →
    q ≠ addr 513 → q ≠ addr 256 + 24 → t.getMem q = s.getMem q
  step : word t (addr 256) 24 = 1

theorem BeforeInsert.pair (a : BeforeInsert s t) : PairKept s t := by
  refine ⟨a.regs,fun q lo hi => a.mem q (by omega) (by omega) ?_ ?_⟩ <;>
    rintro rfl <;> exact absurd hi (by decide)

theorem Loaded.draw_frame (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v ∧ BeforeInsert s v := by
  obtain ⟨u,path,e,t,_,tip,_,a,parsed,destSlot,entry⟩ := r.right_entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rec₁,par⟩ := r.trace
  have mode : u.getReg .x7 = 0 := (entry.kept _ (by decide)).trans
    ((parsed.regs _ (by decide)).trans ((tip.kept.regs _ (by decide)).trans par.mode))
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with | keygen => exact TopTwins.keygen | sign => exact TopTwins.signerLegacy
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with | keygen => exact TopSeek.keygen | sign => exact TopSeek.signer
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,k,run,cost,out⟩ := ready.run twins e.pc
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]; cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have no (p : Word) : z.getMem p = u.getMem p := by
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩; · exact same p; · omega
  have keep (p : Word) (ne : p ≠ addr 513) : x.getMem p = u.getMem p :=
    (rest p (by rw [e.frame]; exact ne)).trans (no p)
  have back (p : Word) (ne : p ≠ addr 513)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) :
      x.getMem p = s.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have parent : field x 20 = addr 256 := by
    rw [field,node,word,back _ (by decide) (by decide) (by decide)]
    have q := tip.parent; rwa [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
  obtain ⟨v,next,dest,kept,frame,draw,other,step,side,cursor⟩ := resume code here
    (by rw [node]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [node]; unfold Span; decide)
  have st : word x (field x 20) 24 = 1 := by
    rw [parent,word,back _ (by decide) (by decide) (by decide)]; exact par.step
  have sib : x.getReg .x4 ^^^ 64 = addr 512 := by rw [node]; rfl
  have same (p : Word) : v.getMem p = x.getMem p := congrFun kept.mem p
  have old := out.start; rw [e.frame] at old
  rw [sib,first_eq,word,back _ (by decide) (by decide) (by decide)] at cursor
  rw [st] at step side
  refine ⟨v,_,LeafAll.join path (LeafAll.steps (run.trans next)),by omega,dest,
    ⟨frame.trans parent,(kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans mode),
      draw.trans node,other.trans sib,step,side,cursor,?_,
      by rw [word,word,same,back _ (by decide) (by decide) (by decide)],
      by rw [label,word,same,back _ (by decide) (by decide) (by decide),
           par.keep _ (by decide) (by decide)]; exact clear rec₁.label,
      by rw [label,word,same,keep _ (by decide)]; exact clear e.label,
      fun p hp => (same p).trans (back p (by rintro rfl; exact absurd hp (by decide))
        (by omega) (.inr hp))⟩,
    (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans e.stack),
    ?_,?_,fun p lo hi right _ => (same p).trans (back p right (by omega) (.inl (by omega))),
    by rw [word,same,back _ (by decide) (by decide) (by decide)]; exact par.step⟩
  · rw [← first_eq,first,same,old,e.keep _ (by decide) (by decide)]
    have q := tip.start; rwa [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
  · rw [same,keep _ (by decide),entry.mem _ (.inl (by
      rw [show TopHash.slot a = 0x4bbcb8 from destSlot.trans tip.slot]; decide)),parsed.tree]
    exact congrFun tip.kept.mem _
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans
        ((entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (tip.kept.regs _ (by decide)))))

theorem Loaded.right_draw_full (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v ∧ PairKept s v := by
  obtain ⟨v,k,path,le,pc,d,b⟩ := r.draw_frame
  exact ⟨v,k,path,le,pc,d,b.pair⟩

theorem Loaded.right_draw (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v := by
  obtain ⟨v,k,path,le,pc,d,_⟩ := r.draw_frame
  exact ⟨v,k,path,le,pc,d⟩
end
section
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s v : MachineState}

structure FirstPair (m : Mode) (s w : MachineState) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = addr 256
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = 0x4bbb50
  right : w.getReg .x18 = 0x4bbcb8
  cursor : word w (addr 256) 28 = 0x4bbb70
  keep : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → w.getMem p = s.getMem p

theorem RightDraw.pair_step (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w ∧
      w.getReg .x2 = v.getReg .x2 ∧
      (∀ r ∈ FirstEntry.persistent, w.getReg r = v.getReg r) ∧
      (∀ q, q ≠ addr 256 + 24 → w.getMem q = v.getMem q) ∧
      word w (addr 256) 24 = word v (addr 256) 24 := by
  have c : CodeAt m.image (seek m) TopSeek.code := by
    cases m with | keygen => exact TopSeek.keygen | sign => exact TopSeek.signer
  obtain ⟨x,row,atScan,r⟩ := TopSeek.range c pc
    (by rw [d.other]; unfold Span; decide) (by rw [d.drawn]; unfold Span; decide)
  have lazy : batch v = false := by rw [batch,d.mode]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have ptr := r.drawPtr
  rw [current,startAt,first_eq,d.drawn,d.start,displacement,d.step] at ptr
  have pos : x.getReg .x20 = 0x4bbcb8 := ptr
  have stop : x.getReg .x22 = 0x4bbb70 := by
    rw [r.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,d.other,d.sibling,start,displacement,d.step,d.side]; rfl
  obtain ⟨y,read,here,keep,yp,_,side,cursor,draw,key,last⟩ :=
    scan c atScan (by rw [pos]; unfold Span; decide)
  have frame := yp.trans (r.frame.trans d.frame)
  have p : slot y 0 = 0x4bbb50 := by rw [slot,cursor,r.cursor,d.cursor,start]; rfl
  have more : Present y 0 := by rw [Present,p,last,stop]; unfold Span; decide
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,pos,p]
    have a : label x 0x4bbcb8 = 0 := by rw [label,word,MachineState.getMem,r.mem]; exact d.right
    rw [a,label,word,MachineState.getMem,keep.mem,r.mem]; exact d.left.symm
  obtain ⟨w,test,dest,write,left,right⟩ := found c here
    (by rw [frame]; unfold Span; decide) (n := 0) (fun i hi => by omega) more same
  rw [side,r.side,d.side,p,draw,pos] at left right
  have saved := write.stored; rw [stateAddr,frame,p] at saved
  have mem (q : Word) (ne : q ≠ addr 256 + 24) : w.getMem q = v.getMem q := by
    rw [write.keep q (by rw [stateAddr,frame]; exact ne),MachineState.getMem,keep.mem,r.mem]; rfl
  refine ⟨w,(row.trans read).trans test,⟨dest,write.frame.trans frame,
    (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.mode)),left,right,
    by change (extractWord32 (w.getMem (addr 256 + 24)) 1).zeroExtend 64 = 0x4bbb70
       rw [saved,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl,
    fun q hq => (mem q (by rintro rfl; exact absurd hq (by decide))).trans (d.keep q hq)⟩,
    (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans (r.regs _ (by decide))),
    ?_,mem,?_⟩
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans (r.regs _ (by decide)))
  · change (extractWord32 (w.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,keep.mem,r.mem]
    rfl

theorem RightDraw.pair_full (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w ∧ PairKept v w := by
  obtain ⟨w,test,out,_,regs,mem,_⟩ := d.pair_step pc start
  exact ⟨w,test,out,regs,fun q _ hi => mem q (by rintro rfl; exact absurd hi (by decide))⟩

theorem RightDraw.pair (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w := by
  obtain ⟨w,test,out,_⟩ := d.pair_full pc start
  exact ⟨w,test,out⟩

theorem Loaded.first_partner (r : Loaded m h seed ra sp s)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w := by
  obtain ⟨v,k,path,le,pc,d⟩ := r.right_draw
  obtain ⟨w,test,out⟩ := d.pair pc start
  exact ⟨w,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps test))
    (by omega) (by omega) rfl,le,out⟩
end
#print axioms RightDraw.pair
#print axioms Loaded.first_partner
end Alias29.U2752.HT3.Launch
