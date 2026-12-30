import HT3LaunchInsert2752

/-! Keep the installed fields needed for the next ascent. The two
writes in the protected interval are the saved pair cursor and the
new END of frame 256. START survives the latter write. -/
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

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u v : MachineState}

structure InsertFrame (s u : MachineState) : Prop where
  frame : u.getReg .x4 = addr 256
  mode : u.getReg .x7 = 0
  parent : field u 20 = addr 128
  start : word u (addr 256) 0 = 0x48f450
  keep : ∀ q : Word, 0x94000 ≤ q.toNat → q.toNat < 0x96080 →
    q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q
  regs : ∀ r ∈ FirstEntry.persistent, u.getReg r = s.getReg r

/-- The triple buffer, all installed frames and the saved link.
The first right tip changes END in frame 513. The matching parent
changes its cursor and END in frame 256. -/
structure InsertKeep (s u : MachineState) : Prop where
  stack : u.getReg .x2 = s.getReg .x2
  tree : u.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 →
    q ≠ addr 513 → q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q

/-- The live cursor after the first successful return is needed
when an ancestor asks for another result. The low half of the
STEP/CUR doubleword survives the write to its high half. -/
structure SavedDraw (u : MachineState) : Prop where
  step : word u (addr 256) 24 = 1
  cursor : word u (addr 256) 28 = 0x4bbb70
  right : word u (addr 513) 0 = 0x4bbcb8

theorem SavedDraw.move (d : SavedDraw u)
    (keep : ∀ q ∈ [addr 256+24,addr 513], v.getMem q = u.getMem q) : SavedDraw v := by
  refine ⟨?_,?_,?_⟩
  · change (extractWord32 (v.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [keep _ (by decide)]; exact d.step
  · change (extractWord32 (v.getMem (addr 256+24)) 1).zeroExtend 64 = _
    rw [keep _ (by decide)]; exact d.cursor
  · rw [← first_eq,first,keep _ (by decide)]; exact d.right

private structure BeforeInsert (s t : MachineState) : Prop where
  stack : t.getReg .x2 = s.getReg .x2
  tree : t.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ r ∈ FirstEntry.persistent, t.getReg r = s.getReg r
  mem : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 →
    q ≠ addr 513 → q ≠ addr 256 + 24 → t.getMem q = s.getMem q
  step : word t (addr 256) 24 = 1

private theorem BeforeInsert.pair (a : BeforeInsert s t) : PairKept s t := by
  refine ⟨a.regs,fun q lo hi => a.mem q (by omega) (by omega) ?_ ?_⟩ <;>
    rintro rfl <;> exact absurd hi (by decide)

private theorem label_zero {x : BitVec 32} (zero : x.toNat = 0) : x.zeroExtend 64 = 0 := by
  have eq : x = 0 := BitVec.eq_of_toNat_eq zero
  rw [eq]
  rfl

/-- Recover the draw with a frame that extends past frame 256's
cursor to include the entire sibling. -/
private theorem draw_frame (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v ∧ BeforeInsert s v := by
  obtain ⟨u,path,e,t,_,tip,_,a,parsed,destSlot,entry⟩ := r.right_entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rec₁,par⟩ := r.trace
  have mode : u.getReg .x7 = 0 := (entry.kept _ (by decide)).trans
    ((parsed.regs _ (by decide)).trans ((tip.kept.regs _ (by decide)).trans par.mode))
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have seekCode : CodeAt m.image (seek m) TopSeek.code := by
    have eq : seek m = TopCombine.loc (LeafAll.caller m) 141 := by cases m <;> rfl
    rw [eq]; exact code.scan
  have layout : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,k,run,cost,out⟩ := layout.run twins e.pc
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have no (p : Word) : z.getMem p = u.getMem p := by
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  have keep (p : Word) (ne : p ≠ addr 513) : x.getMem p = u.getMem p :=
    (rest p (by rw [e.frame]; exact ne)).trans (no p)
  have back (p : Word) (ne : p ≠ addr 513)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) :
      x.getMem p = s.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have parent : field x 20 = addr 256 := by
    rw [field,node,word,back _ (by decide) (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  obtain ⟨v,next,dest,kept,frame,draw,other,step,side,cursor⟩ := resume seekCode here
    (by rw [node]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [node]; unfold Span; decide)
  have st : word x (field x 20) 24 = 1 := by
    rw [parent,word,back _ (by decide) (by decide) (by decide)]
    exact par.step
  have sib : x.getReg .x4 ^^^ 64 = addr 512 := by rw [node]; rfl
  have same (p : Word) : v.getMem p = x.getMem p := congrFun kept.mem p
  have old := out.start
  rw [e.frame] at old
  rw [sib,first_eq,word,back _ (by decide) (by decide) (by decide)] at cursor
  rw [st] at step side
  refine ⟨v,_,LeafAll.join path (LeafAll.steps (run.trans next)),by omega,dest,
    ⟨frame.trans parent,?_,draw.trans node,other.trans sib,step,side,cursor,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans mode)
  · rw [← first_eq,first,same,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  · rw [word,word,same,back _ (by decide) (by decide) (by decide)]
  · rw [label,word,same,back _ (by decide) (by decide) (by decide),
      par.keep _ (by decide) (by decide)]
    exact label_zero rec₁.label
  · rw [label,word,same,keep _ (by decide)]
    exact label_zero e.label
  · intro p hp
    exact (same p).trans (back p (by rintro rfl; exact absurd hp (by decide)) (by omega) (.inr hp))
  · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans e.stack)
  · rw [same,keep _ (by decide),entry.mem _ (.inl (by
      rw [show TopHash.slot a = 0x4bbcb8 from destSlot.trans tip.slot]
      decide)),parsed.tree]
    exact congrFun tip.kept.mem _
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans
        ((entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (tip.kept.regs _ (by decide)))))
  · intro p lo hi right _
    exact (same p).trans (back p right (by omega) (.inl (by omega)))
  · rw [word,same,back _ (by decide) (by decide) (by decide)]
    exact par.step

/-- The pair run has a fixed length. Keep all words except its cursor
write through the first successful comparison. -/
private theorem pair_frame (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) (prior : BeforeInsert s v) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w ∧ BeforeInsert s w ∧
      word w (addr 513) 0 = 0x4bbcb8 ∧ label w 0x4bbcb8 = 0 := by
  have c : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨x,row,atScan,r⟩ := TopSeek.range c pc
    (by rw [d.other]; unfold Span; decide) (by rw [d.drawn]; unfold Span; decide)
  have lazy : batch v = false := by rw [batch,d.mode]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have ptr := r.drawPtr
  rw [current,startAt,first_eq,d.drawn,d.start,displacement,d.step] at ptr
  have pos : x.getReg .x20 = 0x4bbcb8 := ptr
  have stop : x.getReg .x22 = 0x4bbb70 := by
    rw [r.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,d.other,d.sibling,start,displacement,d.step,d.side]
    rfl
  obtain ⟨y,read,here,keep,yp,_,side,cursor,draw,key,last⟩ :=
    scan c atScan (by rw [pos]; unfold Span; decide)
  have frame := yp.trans (r.frame.trans d.frame)
  have p : slot y 0 = 0x4bbb50 := by
    rw [slot,cursor,r.cursor,d.cursor,start]
    rfl
  have more : Present y 0 := by rw [Present,p,last,stop]; unfold Span; decide
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,pos,p]
    have a : label x 0x4bbcb8 = 0 := by
      rw [label,word,MachineState.getMem,r.mem]
      exact d.right
    rw [a,label,word,MachineState.getMem,keep.mem,r.mem]
    exact d.left.symm
  obtain ⟨w,test,dest,write,left,right⟩ := found c here
    (by rw [frame]; unfold Span; decide) (n := 0) (fun i hi => by omega) more same
  rw [side,r.side,d.side,p,draw,pos] at left right
  have saved := write.stored
  rw [stateAddr,frame,p] at saved
  have step : word w (addr 256) 24 = 1 := by
    change (extractWord32 (w.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,keep.mem,r.mem]
    exact prior.step
  have cur : word w (addr 256) 28 = 0x4bbb70 := by
    change (extractWord32 (w.getMem (addr 256+24)) 1).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl
  refine ⟨w,(row.trans read).trans test,⟨dest,write.frame.trans frame,?_,left,right,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.mode))
  · exact cur
  · intro q hq
    rw [write.keep q (by rw [stateAddr,frame]; rintro rfl; exact absurd hq (by decide)),
      MachineState.getMem,keep.mem,r.mem]
    exact d.keep q hq
  · exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans prior.stack))
  · rw [write.keep _ (by rw [stateAddr,frame]; decide),MachineState.getMem,keep.mem,r.mem]
    exact prior.tree
  · intro reg hr
    refine Eq.trans ?_ (prior.regs reg hr)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans (r.regs _ (by decide)))
  · intro q lo hi right ne
    rw [write.keep q (by rw [stateAddr,frame]; exact ne),MachineState.getMem,keep.mem,r.mem]
    exact prior.mem q lo hi right ne
  · exact step
  · rw [word,write.keep _ (by rw [stateAddr,frame]; decide),MachineState.getMem,keep.mem,r.mem]
    exact d.start
  · rw [label,word,write.keep _ (by rw [stateAddr,frame]; decide),MachineState.getMem,keep.mem,r.mem]
    exact d.right

private theorem installed (r : Loaded m h seed ra sp s) :
    word s (addr 256) 0 = 0x48f450 ∧ word s (addr 256) 20 = addr 128 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,record,parent⟩ := r.trace
  obtain ⟨a,v,heap,mem⟩ := record.snapshot.init
  have rd (off : Nat) (lo : 0x96000 ≤ (addr 256 + alignToDword (BitVec.ofNat 64 off)).toNat)
      (hi : (addr 256 + alignToDword (BitVec.ofNat 64 off)).toNat < 0x96018) :
      word s (addr 256) off = (v.getWord32 (addr 256 + BitVec.ofNat 64 off)).zeroExtend 64 := by
    have same (p : Word) (low : 0x96000 ≤ p.toNat) (high : p.toNat < 0x96018) :
        s.getMem p = v.getMem p := by
      refine (parent.keep p ?_ ?_).trans (mem p (by omega) (by omega)) <;>
        rintro rfl <;> exact absurd high (by decide)
    rw [← word_eq_getWord32 (p := addr 256) (by decide),word,word,same _ lo hi]
  have data := heap.readback 256 (by decide) (by decide)
  have list : ((Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  exact ⟨(rd 0 (by decide) (by decide)).trans ((congrArg (BitVec.zeroExtend 64) data.start).trans list),
    (rd 20 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) data.parent)⟩

private theorem after_insert (r : Loaded m h seed ra sp s) (pair : FirstPair m s t)
    (prior : BeforeInsert s t) (draw : SavedDraw t) (table : Matched.Table t 0 1)
    (out : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 1) :
    InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u ∧ label u 0x4bbcb8 = label t 0x4bbcb8 := by
  obtain ⟨initial,parent⟩ := installed r
  have start : TopHash.start t = 0x48f450 := by
    rw [TopHash.start,pair.frame,prior.mem _ (by decide) (by decide) (by decide) (by decide)]
    exact initial
  have pos := table.count
  rw [start] at pos
  have slotEq : (TopHash.slot t).toNat = 0x48f450 := pos.symm
  have frame := (out.regs .x4 (by decide)).trans pair.frame
  have safe (p : Word) (hi : p.toNat < 0xb2010) (ne : p ≠ addr 256)
      (tree : p = 0x2008 ∨ 0x80000 ≤ p.toNat) : u.getMem p = t.getMem p := by
    obtain ⟨v,fresh,done⟩ := out.scan
    obtain ⟨z,scan,_,kept⟩ := done.scan
    obtain ⟨w,parsed,slot,entry⟩ := fresh.saved
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · rw [kept p (by rw [fresh.frame,pair.frame]; exact ne),same,
        entry.mem _ (.inl (by rw [slot,slotEq]; omega))]
      rcases tree with rfl | lo
      · exact parsed.tree
      · exact parsed.mem _ (.inr (by omega))
    · omega
  have all : InsertKeep s u := ⟨(out.regs _ (by decide)).trans prior.stack,
    (safe _ (by decide) (by decide) (.inl rfl)).trans prior.tree,
    fun p lo hi right ne cur =>
      (safe p hi ne (.inr lo)).trans (prior.mem p lo hi right cur)⟩
  have keep (p : Word) (lo : 0x94000 ≤ p.toNat) (hi : p.toNat < 0x96080)
      (ne : p ≠ addr 256) (cur : p ≠ addr 256 + 24) : u.getMem p = s.getMem p :=
    all.mem p (by omega) (by omega) (by rintro rfl; exact absurd hi (by decide)) ne cur
  refine ⟨⟨frame,(out.regs _ (by decide)).trans pair.mode,?_,?_,keep,?_⟩,all,draw.move ?_,?_⟩
  · rw [field,frame,word,keep _ (by decide) (by decide) (by decide) (by decide)]
    exact parent
  · have st := out.startEq.trans start
    rw [TopHash.start,frame] at st
    exact st
  · intro reg hr
    refine Eq.trans ?_ (prior.regs reg hr)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact safe _ (by decide) (by decide) (.inr (by decide))
  · obtain ⟨v,fresh,done⟩ := out.scan
    obtain ⟨_,scan,_,kept⟩ := done.scan
    obtain ⟨_,parsed,slot,entry⟩ := fresh.saved
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = _
      rw [kept _ (by rw [fresh.frame,pair.frame]; decide),same,
        entry.mem _ (.inr (by rw [slot,slotEq]; decide)),parsed.mem _ (by decide)]
      rfl
    · omega

/-- Carry the larger memory interval through the right tip and
its first successful pair insertion. -/
theorem Loaded.first_insert_label (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u ∧
      label u 0x4bbcb8 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  obtain ⟨v,i,path,hi,pc,d,a⟩ := draw_frame r
  obtain ⟨t,steps,pair,b,right,zero⟩ := pair_frame d pc parent.start a
  have front : Runs m h s t (105+i) (252+i) 1 :=
    LeafAll.price_eq (LeafAll.join path (LeafAll.steps steps)) (by omega) (by omega) rfl
  obtain ⟨ports,space,room⟩ := pair.ready r b.pair
  obtain ⟨u,j,tail,hj,here,inserted⟩ := pair.insert ports space h
  obtain ⟨f,keep,saved,eq⟩ := after_insert r pair b ⟨b.step,pair.cursor,right⟩ space inserted
  refine ⟨u,i+j,LeafAll.price_eq (LeafAll.join front tail) (by omega) (by omega) rfl,
    by omega,⟨here,⟨t,i,j,front,hi,pair,tail,hj,inserted⟩,?_⟩,
    f,keep,saved,eq.trans zero⟩
  intro q bank
  exact (pair.marks inserted room q bank).trans (pair.keep q (le_trans (by decide) bank.1))

theorem Loaded.first_insert_saved (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u := by
  obtain ⟨u,k,path,hk,i,f,b,d,_⟩ := r.first_insert_label
  exact ⟨u,k,path,hk,i,f,b,d⟩

theorem Loaded.first_insert_keep (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u := by
  obtain ⟨u,k,path,hk,i,f,b,_⟩ := r.first_insert_saved
  exact ⟨u,k,path,hk,i,f,b⟩

/-- Recover the frame for the same witness as the first insertion.
The costs include the right tip and the first matched pair. -/
theorem Loaded.first_insert_frame (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u := by
  obtain ⟨u,k,path,hk,r,f,_⟩ := r.first_insert_keep
  exact ⟨u,k,path,hk,r,f⟩

#print axioms SavedDraw.move
#print axioms Loaded.first_insert_label
#print axioms Loaded.first_insert_saved
#print axioms Loaded.first_insert_keep
#print axioms Loaded.first_insert_frame
#print axioms draw_frame
end Alias29.U2752.HT3.Launch
