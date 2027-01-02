import HT3LaunchLazyRow2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {u p y : MachineState} {a : Draw} {k : Nat}

def Entry (m : Mode) (u : MachineState) (a : Draw) (k : Nat) : Prop :=
  (k = 16 ∧ u.pc = loc (seek m) 18 ∧ u.getReg .x4 = addr a.child ∧
    field u 20 = addr a.j ∧ a.seen = 0) ∨
  (k = 25 ∧ u.pc = seek m ∧ u.getReg .x4 = addr a.j ∧ DrawRow u a.j ∧
    word u (addr a.j) 28 = a.cursor)

structure AtRange (m : Mode) (u p : MachineState) (a : Draw) : Prop extends Kept u p where
  pc : p.pc = loc (seek m) 24
  frame : p.getReg .x4 = addr a.j
  draw : p.getReg .x9 = addr a.child
  opp : p.getReg .x8 = addr a.sibling
  step : p.getReg .x13 = BitVec.ofNat 64 a.step
  bit : p.getReg .x14 = a.bit
  cursor : p.getReg .x16 = a.cursor

private theorem children (j : Nat) (bound : j < 412) :
    addr (2*j) ≠ 0 ∧ addr (2*j) + 64 = addr (2*j+1) := by
  have l := Frames.addr_nat (j := 2*j) (by omega)
  have r := Frames.addr_nat (j := 2*j+1) (by omega)
  have num : (64 : Word).toNat = 64 := rfl
  constructor
  · intro e
    rw [e] at l
    change 0 = _ at l
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

theorem Entry.range (e : Entry m u a k) (l : Layout u a) :
    ∃ p, Steps m.image u (k-10) (k-10) p ∧ AtRange m u p a := by
  have code := seek_code m
  obtain ⟨node,drawn,sibling⟩ := l.frames
  rcases e with ⟨rfl,pc,frame,parent,zero⟩ | ⟨rfl,pc,frame,row,cur⟩
  · have sib : u.getReg .x4 ^^^ 64 = addr a.sibling := by
      rw [frame,Draw.child,Draw.sibling]
      split
      · exact (siblings ⟨a.j,l.hi⟩).2
      · exact (siblings ⟨a.j,l.hi⟩).1
    obtain ⟨p,up,here,kept,f,draw,other,step,bit,cursor⟩ :=
      resume code pc (frame.symm ▸ drawn) (parent.symm ▸ node) (sib.symm ▸ sibling)
    rw [parent,l.step] at step bit
    rw [sib,first_eq,l.start] at cursor
    exact ⟨p,up,kept,here,f.trans parent,draw.trans frame,other.trans sib,step,bit.trans l.side,
      by rw [Draw.cursor,zero,Nat.mul_zero,BitVec.add_zero]; exact cursor⟩
  obtain ⟨inner,succ⟩ := children a.j l.hi
  have nr : root u = false := by rw [root,frame]; exact beq_eq_false_iff_ne.mpr row.nonroot
  have free : full u = false := by rw [full,field,field,frame,row.room]; rfl
  have branch : tip u = false := by rw [tip,field,frame,row.left]; exact beq_eq_false_iff_ne.mpr inner
  obtain ⟨t,visit,here,f,keep⟩ := TopSeek.seek code pc (frame.symm ▸ node)
  simp only [seekPC,seekCost,nr,free,branch,Bool.false_eq_true,if_false] at visit here
  have same (i : Nat) : field t i = word u (addr a.j) i := by
    rw [field,f,frame,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  obtain ⟨p,run,next,c⟩ := TopSeek.join code here (by rw [f,frame]; exact node)
  have pending : TopSeek.live t = true := by rw [TopSeek.live,same,cur]; exact bne_iff_ne.mpr l.cursor_ne
  have base := c.frame
  simp only [joinCost,joinPC,pending,Bool.true_or,if_true] at run next base
  refine ⟨p,visit.trans run,keep.trans c.toKept,next,base.trans (f.trans frame),?_,?_,
    by rw [c.step,same,l.step],by rw [c.bit,same,l.step,l.side],by rw [c.cursor,same,cur]⟩
  · rw [c.drawn,TopSeek.draw,same,same,row.left,l.step,TopSeek.offset,l.side,Draw.bit,Draw.child]
    split
    · exact succ
    · exact BitVec.add_zero _
  · rw [c.partner,TopSeek.other,same,same,row.left,l.step,TopSeek.offset,l.side,Draw.bit,Draw.sibling]
    split
    · exact BitVec.add_zero _
    · exact succ

structure AtScan (m : Mode) (u y : MachineState) (a : Draw) : Prop extends Kept u y where
  pc : y.pc = loc (seek m) 39
  frame : y.getReg .x4 = addr a.j
  step : y.getReg .x13 = BitVec.ofNat 64 a.step
  bit : y.getReg .x14 = a.bit
  cursor : y.getReg .x16 = a.cursor
  draw : y.getReg .x20 = a.drawn
  key : y.getReg .x21 = label u a.drawn
  last : y.getReg .x22 = a.partner a.remaining

theorem Entry.scan (e : Entry m u a k) (l : Layout u a) :
    ∃ y, Steps m.image u k k y ∧ AtScan m u y a := by
  obtain ⟨p,front,b⟩ := e.range l
  have code := seek_code m
  obtain ⟨_,drawn,sibling⟩ := l.frames
  have lazy : batch p = false := by rw [batch,b.regs _ (by decide),l.mode]; rfl
  obtain ⟨x,row,here,r⟩ := TopSeek.range code b.pc (by rw [b.opp]; exact sibling)
    (by rw [b.draw]; exact drawn)
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row here
  have off : displacement p = BitVec.ofNat 64 (32*a.k) := by
    rw [displacement,b.step,l.offset]
  have ptr : x.getReg .x20 = a.drawn := by
    rw [r.drawPtr,current,startAt,first_eq,b.draw,off,word,MachineState.getMem,b.mem]
    exact l.draw
  have stop : x.getReg .x22 = a.partner a.remaining := by
    rw [r.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,b.opp,off,b.bit,l.last,← l.start,
      word,word,MachineState.getMem,MachineState.getMem,b.mem]
  obtain ⟨y,load,test,copy,frame,step,bit,cursor,draw,key,last⟩ :=
    TopSeek.scan code here (by rw [ptr]; exact ⟨l.valid.2.2,(slot_span l.valid).hi⟩)
  have price : k - 10 + 9 + 1 = k := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  refine ⟨y,((front.trans row).trans load).of_eq price price,
    (b.toKept.trans r.toKept).trans copy,test,frame.trans (r.frame.trans b.frame),
    step.trans (r.step.trans b.step),bit.trans (r.side.trans b.bit),
    cursor.trans (r.cursor.trans b.cursor),draw.trans ptr,?_,last.trans stop⟩
  rw [key,ptr,label,label,word,word,MachineState.getMem,MachineState.getMem,r.mem,b.mem]
end
section
open ShrincsGolf RiscvZkvm.Rv64
variable {m : Mode} {u y t : MachineState} {a : Draw} {k i : Nat}

structure Saved (u t : MachineState) (a : Draw) : Prop where
  frame : t.getReg .x4 = addr a.j
  mode : t.getReg .x7 = 0
  regs : RegsPreserved scratch u t
  keep : ∀ q, q ≠ addr a.j + 24 → t.getMem q = u.getMem q

structure Found (m : Mode) (u t : MachineState) (a : Draw) (i : Nat) : Prop extends Saved u t a where
  lt : i < a.remaining
  skipped : a.missed u i
  hit : a.equal u i
  pc : t.pc = loc (seek m) 99
  step : word t (addr a.j) 24 = BitVec.ofNat 64 a.step
  cur : word t (addr a.j) 28 = a.partner i + 32
  left : t.getReg .x17 = a.left i
  right : t.getReg .x18 = a.rhs i

structure Exhausted (m : Mode) (u t : MachineState) (a : Draw) : Prop extends Saved u t a where
  skipped : a.missed u a.remaining
  pc : t.pc = seek m
  step : word t (addr a.j) 24 = BitVec.ofNat 64 (a.step+1)
  cur : word t (addr a.j) 28 = 0

theorem AtScan.present (b : AtScan m u y a) (l : Layout u a) (hi : i < a.remaining) :
    Present y i := by
  have ok := l.partner hi
  have idx : slot y i = a.partner i := by rw [slot,b.cursor]; rfl
  rw [Present,idx,b.last]
  refine ⟨?_,ok.2.2,(slot_span ok).hi⟩
  rw [BitVec.ult,decide_eq_true_eq,l.at_index hi.le,l.at_index le_rfl]
  omega

theorem AtScan.eq_label (b : AtScan m u y a) (i : Nat) :
    y.getReg .x21 = label y (slot y i) ↔ a.equal u i := by
  rw [b.key,slot,b.cursor,label,label,word,word,MachineState.getMem,MachineState.getMem,b.mem]
  rfl

theorem AtScan.skipped (b : AtScan m u y a) (l : Layout u a) (le : i ≤ a.remaining)
    (none : a.missed u i) : Skipped y i :=
  fun r hr => ⟨b.present l (lt_of_lt_of_le hr le),fun eq => none r hr ((b.eq_label r).mp eq)⟩

theorem AtScan.save {w : Word} (b : AtScan m u y a) (l : Layout u a) (out : Write y t w) :
    Saved u t a := by
  have regs : RegsPreserved scratch u t :=
    b.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨out.frame.trans b.frame,(regs _ (by decide)).trans l.mode,regs,?_⟩
  intro q ne
  exact (out.keep q (by rw [stateAddr,b.frame]; exact ne)).trans (congrFun b.mem q)

theorem Entry.found (e : Entry m u a k) (l : Layout u a)
    (hi : i < a.remaining) (no : a.missed u i) (eq : a.equal u i) :
    ∃ t, Steps m.image u (k+(4*i+9)) (k+(4*i+9)) t ∧ Found m u t a i := by
  obtain ⟨y,front,b⟩ := e.scan l
  obtain ⟨t,run,pc,out,left,right⟩ := TopSeek.found (seek_code m) b.pc
    (by rw [b.frame]; exact l.frames.1) (b.skipped l hi.le no) (b.present l hi)
    ((b.eq_label i).mpr eq)
  have idx : slot y i = a.partner i := by rw [slot,b.cursor]; rfl
  have stored := out.stored
  rw [stateAddr,b.frame,idx] at stored
  rw [b.bit,idx,b.draw] at left right
  refine ⟨t,front.trans run,b.save l out,hi,no,eq,pc,?_,?_,?_,?_⟩
  · change (extractWord32 (t.getMem (addr a.j+24)) 0).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,b.mem]
    exact l.step
  · change (extractWord32 (t.getMem (addr a.j+24)) 1).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]
    have bound := (l.partner hi).2.1
    have a32 : (32 : Word).toNat = 32 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth]
    rw [BitVec.toNat_add_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · rw [left,Draw.bit,Draw.left]; cases a.right <;> rfl
  · rw [right,Draw.bit,Draw.rhs]; cases a.right <;> rfl

theorem Entry.exhausted (e : Entry m u a k) (l : Layout u a)
    (no : a.missed u a.remaining) :
    ∃ t, Steps m.image u (k+(4*a.remaining+5)) (k+(4*a.remaining+5)) t ∧ Exhausted m u t a := by
  obtain ⟨y,front,b⟩ := e.scan l
  obtain ⟨t,run,pc,out,_⟩ := exhausted_range (seek_code m) b.pc
    (by rw [b.frame]; exact l.frames.1) (b.skipped l le_rfl no)
    (by rw [slot,b.cursor,b.last,Draw.partner]; simp [BitVec.ult])
  have stored := out.stored
  rw [incWord,stateAddr,b.frame,b.step] at stored
  refine ⟨t,front.trans run,b.save l out,no,pc,?_,?_⟩
  · change (extractWord32 (t.getMem (addr a.j+24)) 0).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1,BitVec.ofNat_add]
    have lt := l.size
    have one : (1 : Word).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · change (extractWord32 (t.getMem (addr a.j+24)) 1).zeroExtend 64 = _
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits divisor)
variable {m : Mode} {h : Hash} {s u t : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {n p i : Nat}

theorem Layout.node (l : Layout u a) : (addr a.j).toNat + 64 ≤ 0xb2000 := by
  have hi := l.hi
  rw [Frames.addr_nat (by omega)]
  omega

theorem Layout.state (l : Layout u a) : (addr a.j + 24).toNat = (addr a.j).toNat + 24 := by
  have h := l.node
  have n24 : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega),n24]

theorem Saved.live (b : Saved u t a) (l : Layout u a) (live : LiveHeap s u w) :
    LiveHeap s t ((addr a.j+24) :: w) := by
  have hi := l.hi
  have far := (frame_bounds (j := a.j) (by have := l.lo; omega) (by omega)).1
  refine ⟨(b.keep _ (far.ne 24 0x2008 (by decide) (by decide)).symm).trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (b.keep q safe.1).trans (live.keep q lo hi safe.2)

theorem Saved.marks (b : Saved u t a) (l : Layout u a) :
    ∀ q, Retained.Bank q → t.getMem q = u.getMem q := by
  intro q bank
  apply b.keep
  rintro rfl
  have hi := l.node
  have low := bank.1
  rw [l.state] at low
  omega

theorem Layout.link (l : Layout u a) (link : 0xb2000 ∉ w) :
    0xb2000 ∉ addr a.j :: (addr a.j+24) :: w := by
  have hi := l.node
  have base : (0xb2000 : Word).toNat = 0xb2000 := rfl
  have ptr := l.state
  simp only [List.mem_cons,not_or]
  exact ⟨by intro e; have := congrArg BitVec.toNat e; omega,
    by intro e; have := congrArg BitVec.toNat e; omega,link⟩

structure Output (u : MachineState) (w : List Word) (j n p : Nat) : Prop where
  node : untouched w (addr j + 16)
  caller : untouched w (addr (j/2) + 8)
  fit : Fits p
  modulus : ((Frames.w (Frames.modulus (j/2))).truncate 32).zeroExtend 64 = divisor p
  low : 0xb2010 ≤ (word u (addr j) 0).toNat
  aligned : (word u (addr j) 0).toNat % 8 = 0
  count : (word u (addr j) 0).toNat + 32*n = (word u (addr j) 4).toNat
  high : (word u (addr j) 4).toNat + 32 ≤ 0x830000

theorem Saved.slots (b : Saved u t a) :
    TopHash.start t = word u (addr a.j) 0 ∧ TopHash.slot t = word u (addr a.j) 4 := by
  have diff : addr a.j ≠ addr a.j + 24 := by simp
  rw [TopHash.start,TopHash.slot,b.frame,b.keep _ diff]
  constructor <;> rw [word] <;> simp only [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
    show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] <;> rfl

theorem Found.ready (b : Found m u t a i) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    TopHash.PairReady t ∧ Matched.Table t n p ∧ TopHash.parent t = addr (a.j/2) := by
  have lo := l.lo
  have hi := l.hi
  have node := frame_bounds (j := a.j) (by omega) (by omega)
  have up := frame_bounds (j := a.j/2) (by omega) (by omega)
  have now := Frames.addr_nat (j := a.j) (by omega)
  have above := Frames.addr_nat (j := a.j/2) (by omega)
  have link' : 0xb2000 ∉ (addr a.j+24) :: w := fun hx => l.link link (.tail _ hx)
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := (b.live l live).installed r link'
  have safe (q : Word) (ok : untouched w q) (ne : q ≠ addr a.j+24) :
      untouched ((addr a.j+24) :: w) q := by
    simp only [untouched,List.mem_cons,not_or] at ok ⊢
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ne,ok.2.2.2.2⟩
  have par : TopHash.parent t = addr (a.j/2) := by
    have field := heap.readback a.j (by omega) (by omega)
    rw [TopHash.parent,b.frame]
    refine (live_word mem a.j 20 node.1.align (safe _ o.node ?_)).trans
      ((congrArg (BitVec.zeroExtend 64) field.parent).trans ?_)
    · exact fun e => absurd ((BitVec.add_right_inj _).mp e) (by decide)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have modEq : TopHash.modulus t = divisor p := by
    have field := heap.readback (a.j/2) (by omega) (by omega)
    have ne : addr (a.j/2)+8 ≠ addr a.j+24 := by
      intro eq
      have e := congrArg BitVec.toNat eq
      have n8 : (8 : Word).toNat = 8 := rfl
      rw [l.state,BitVec.toNat_add_of_lt (by omega)] at e
      omega
    rw [TopHash.modulus,par]
    exact (live_word mem (a.j/2) 12 up.1.align (safe _ o.caller ne)).trans
      ((congrArg (BitVec.zeroExtend 64) field.modulus).trans o.modulus)
  obtain ⟨start,slot⟩ := b.toSaved.slots
  have dest : slotOK (TopHash.slot t) := by
    have low := o.low
    have al := o.aligned
    have count := o.count
    rw [slot]
    exact ⟨by omega,o.high,by omega⟩
  have span (q : Word) (valid : slotOK q) : TopHash.Span q 16 := by
    obtain ⟨lb,hb,al⟩ := slot_span valid
    exact ⟨lb,by omega,al⟩
  have ready : TopHash.PairReady t := by
    refine ⟨ports,?_,by rw [b.frame]; exact node.1,?_,?_⟩
    · rw [b.frame,ref]
      intro eq
      rw [eq] at now
      change 0x92040 = _ at now
      omega
    · rw [b.left,Draw.left]
      split
      · exact span _ (l.partner b.lt)
      · exact span _ l.valid
    · rw [b.right,Draw.rhs]
      split
      · exact span _ l.valid
      · exact span _ (l.partner b.lt)
  exact ⟨ready,⟨⟨ready.nodeFrame,par.symm ▸ up.1,slot_span dest,
      by rw [b.frame]; exact node.2.trans dest.1,by rw [par]; exact up.2.trans dest.1⟩,
    by rw [b.frame,start]; exact node.2.trans o.low,
    by rw [start]; exact o.aligned,by rw [start,slot]; exact o.count,o.fit,modEq⟩,par⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {n p i : Nat}

def Draw.words (a : Draw) (u : MachineState) (i : Nat) : Nat → Word
  | 0 => u.getMem (addr a.j + 32)
  | 1 => u.getMem 0x2008
  | 2 => u.getMem (a.left i)
  | 3 => u.getMem (a.left i+8)
  | 4 => u.getMem (a.rhs i)
  | 5 => u.getMem (a.rhs i+8)
  | _ => 0

theorem Found.words (b : Found m u t a i) (l : Layout u a) :
    TopHash.pairWords t = a.words u i := by
  have lo := l.lo
  have hi := l.hi
  have far (q : Word) (ok : slotOK q) : q ≠ addr a.j + 24 ∧ q+8 ≠ addr a.j + 24 := by
    obtain ⟨lb,hb,_⟩ := ok
    have size := l.node
    have state := l.state
    have n8 : (8 : Word).toNat = 8 := rfl
    constructor
    · intro eq; rw [eq] at lb; omega
    · intro eq; rw [← eq,BitVec.toNat_add_of_lt (by omega)] at state; omega
  have left := far (a.left i) (by rw [Draw.left]; split; exact l.partner b.lt; exact l.valid)
  have right := far (a.rhs i) (by rw [Draw.rhs]; split; exact l.valid; exact l.partner b.lt)
  have tree := (frame_bounds (j := a.j) (by omega) (by omega)).1.ne 24 0x2008 (by decide) (by decide)
  funext r
  match r with
  | 0 => rw [TopHash.pairWords,TopHash.header,b.frame,b.keep _
      (fun e => absurd ((BitVec.add_right_inj _).mp e) (by decide))]; rfl
  | 1 => rw [TopHash.pairWords,b.keep _ tree.symm]; rfl
  | 2 => rw [TopHash.pairWords,b.left,b.keep _ left.1]; rfl
  | 3 => rw [TopHash.pairWords,b.left,b.keep _ left.2]; rfl
  | 4 => rw [TopHash.pairWords,b.right,b.keep _ right.1]; rfl
  | 5 => rw [TopHash.pairWords,b.right,b.keep _ right.2]; rfl
  | _+6 => rfl

structure Returned (m : Mode) (h : Hash) (s u t v z : MachineState) (a : Draw)
    (w : List Word) (n p i : Nat) : Prop where
  choice : Found m u t a i
  words : TopHash.pairWords t = a.words u i
  append : PairAppend m h t v z n p
  frame : z.getReg .x4 = addr a.j
  parent : field z 20 = addr (a.j/2)
  start : word z (addr a.j) 0 = word u (addr a.j) 0
  finish : (word z (addr a.j) 4).toNat = (word u (addr a.j) 4).toNat + 32
  step : word z (addr a.j) 24 = BitVec.ofNat 64 a.step
  cur : word z (addr a.j) 28 = a.partner i + 32
  live : LiveHeap s z (addr a.j :: (addr a.j+24) :: w)
  link : 0xb2000 ∉ addr a.j :: (addr a.j+24) :: w
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q

theorem Found.emit (b : Found m u t a i) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    ∃ v z, Returned m h s u t v z a w n p i := by
  obtain ⟨ready,table,par⟩ := b.ready l r live link o
  obtain ⟨v,z,out⟩ := append_pair b.pc b.mode ready table h
  have frame := (out.inserted.regs .x4 (by decide)).trans b.frame
  obtain ⟨start,slot⟩ := b.slots
  have low := o.low
  have high := o.high
  have count := o.count
  have node := l.node
  have keep (d : Word) (small : 0 < d.toNat) (bound : d.toNat < 64) :
      z.getMem (addr a.j+d) = t.getMem (addr a.j+d) := by
    have n := Frames.addr_nat (j := a.j) (by have := l.hi; omega)
    have sum : (addr a.j+d).toNat = (addr a.j).toNat + d.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    exact out.keep _ (by rw [b.frame]; intro eq; rw [eq] at sum; omega)
      (by omega) (.inl (by rw [start]; omega))
  have live' : LiveHeap s t (addr a.j :: (addr a.j+24) :: w) := by
    have prior := b.live l live
    exact ⟨prior.tree,prior.regs,fun q lo hi safe => prior.keep q lo hi (fun hx => safe (.tail _ hx))⟩
  refine ⟨v,z,b,b.words l,out,frame,?_,?_,?_,?_,?_,
    out.live live' (by rw [b.frame]; simp) (by rw [start]; exact low),l.link link,?_⟩
  · rw [field,frame,word,keep _ (by decide) (by decide)]
    rw [TopHash.parent,b.frame] at par
    exact par
  · have start' := out.inserted.startEq.trans start
    rw [TopHash.start,frame] at start'
    rw [← first_eq]; exact start'
  · have end' := out.inserted.endEq
    rw [slot,TopHash.slot,frame] at end'
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
    exact end'
  · rw [word,keep _ (by decide) (by decide)]; exact b.step
  · rw [word,keep _ (by decide) (by decide)]; exact b.cur
  · intro q bank
    have lo := bank.1
    exact (out.keep q (by rw [b.frame]; rintro rfl; omega)
      (by omega) (.inr (by rw [slot]; omega))).trans (b.marks l q bank)

theorem Returned.keep (b : Returned m h s u t v z a w n p i) (q : Word)
    (ne : q ≠ addr a.j) (state : q ≠ addr a.j + 24)
    (outside : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat)
    (away : q.toNat < (word u (addr a.j) 0).toNat ∨ (word u (addr a.j) 4).toNat+32 ≤ q.toNat) :
    z.getMem q = u.getMem q := by
  obtain ⟨start,slot⟩ := b.choice.slots
  exact (PendingRead.insertion_keeps b.append.table b.append.inserted q outside
    (by rw [b.choice.frame]; exact ne) (by rw [start,slot]; exact away)).trans (b.choice.keep q state)
end
#print axioms Found.words
#print axioms Found.emit
#print axioms Returned.keep
end Alias29.U2752.HT3.Launch.Group.Lazy
