import HT3Matched2752
import HT3LaunchSecondInsert2752
import HT3LaunchSecondLoaded2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
variable {s u v : MachineState}

variable {l r dest base : Word} {a : BitVec 256} {p : Nat}

structure JoinedRecord (u : MachineState) (dest l r : Word) (a : BitVec 256) (p : Nat) : Prop where
  lo : u.getMem dest = a.extractLsb' 0 64
  hi : u.getMem (dest + 8) = TopHash.high a
  left : extractWord32 (u.getMem (dest + 16)) 0 = l.truncate 32
  right : extractWord32 (u.getMem (dest + 16)) 1 = r.truncate 32
  label : (extractWord32 (u.getMem (dest + 24)) 0).toNat = a.toNat % 2^120 % p
  twin : extractWord32 (u.getMem (dest + 24)) 1 = 0

theorem JoinedRecord.zero (e : JoinedRecord u dest l r a 1) : TopSeek.label u dest = 0 := by
  have z := e.label
  rw [Nat.mod_one] at z
  have clear : extractWord32 (u.getMem (dest + 24)) 0 = 0 := BitVec.eq_of_toNat_eq z
  change (extractWord32 (u.getMem (dest + 24)) 0).zeroExtend 64 = 0
  rw [clear]; rfl

theorem JoinedRecord.move (e : JoinedRecord u dest l r a p)
    (keep : ∀ q ∈ [dest,dest+8,dest+16,dest+24], v.getMem q = u.getMem q) :
    JoinedRecord v dest l r a p := by
  obtain ⟨lo,hi,left,right,lab,twin⟩ := e
  constructor <;> simp only [keep dest (by simp),keep (dest+8) (by simp),
    keep (dest+16) (by simp),keep (dest+24) (by simp)] <;> assumption

structure EmptyUpdate (s u : MachineState) (dest l r : Word) (a : BitVec 256) (p : Nat) : Prop where
  start : TopHash.start u = dest
  finish : (TopHash.slot u).toNat = dest.toNat + 32
  record : JoinedRecord u dest l r a p
  tree : u.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q : Word, q ≠ s.getReg .x4 → (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) →
    (q.toNat < dest.toNat ∨ dest.toNat + 32 ≤ q.toNat) → u.getMem q = s.getMem q

theorem empty_slot (out : Matched.Inserted base s u a 0 p) :
    TopHash.slot s = TopHash.start u := by
  obtain ⟨x,fresh,_⟩ := out.scan
  have count := fresh.layout.entries
  rw [fresh.cursor,fresh.record] at count
  rw [out.startEq]
  exact BitVec.eq_of_toNat_eq (by simpa using count.symm)

theorem read_empty (out : Matched.Inserted base s u a 0 p) (pos : TopHash.slot s = dest)
    (left : s.getReg .x17 = l) (right : s.getReg .x18 = r)
    (node : 0x2060 ≤ (s.getReg .x4).toNat) :
    EmptyUpdate s u dest l r a p := by
  obtain ⟨x,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,rest⟩ := done.scan
  obtain ⟨y,parsed,slot,entry⟩ := fresh.saved
  have read (q : Word) (ne : q ≠ s.getReg .x4) : u.getMem q = x.getMem q := by
    rw [rest q (by rw [fresh.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same q
    · omega
  have dst := slot.trans pos
  have old := (empty_slot out).symm.trans pos
  have before := fresh.layout.before
  rw [fresh.frame,fresh.cursor,← out.startEq,old] at before
  have room := fresh.layout.room
  rw [fresh.record,pos] at room
  have low : 0x2060 ≤ dest.toNat := by omega
  have value : JoinedRecord x dest l r a p := by
    have lo := entry.lo
    have hi := entry.hi
    have cl := entry.left
    have cr := entry.right
    have lab := entry.label
    have twin := entry.twin
    rw [dst] at lo hi cl cr lab twin
    rw [left] at cl
    rw [right] at cr
    exact ⟨lo,hi,cl,cr,lab,twin⟩
  refine ⟨old,by rw [out.endEq,pos],value.move ?_,?_,?_⟩
  · intro q hq
    apply read
    have lim : MEMORY_BYTES < 2^64 := by decide
    have above (d : Word) (hd : d.toNat ≤ 24) : dest + d ≠ s.getReg .x4 := by
      intro e
      have eq := congrArg BitVec.toNat e
      rw [BitVec.toNat_add_of_lt (by omega)] at eq
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact fun e => by rw [e] at before; omega
    all_goals exact above _ (by decide)
  · rw [read _ (by intro e; rw [← e] at node; exact absurd node (by decide)),
      entry.mem _ (.inl (by rw [dst]; exact lt_of_lt_of_le (by decide) low)),parsed.tree]
  · intro q ne away far
    rw [read q ne,entry.mem q (by rw [dst]; exact far),parsed.mem q away]
end
section
open Uniform2752.JoinLabel (Fits divisor)
open TopSeek
open LeafMark (Mode Runs)
variable {m : Mode} {s t u : MachineState}
  {node up dest l r : Word} {p : Nat}

structure ReturningRight (m : Mode) (s : MachineState) (node l r : Word) : Prop where
  pc : s.pc = loc (seek m) 18
  mode : s.getReg .x7 = 0
  parent : field s 20 = node
  step : word s node 24 = 1
  sibling : word s (s.getReg .x4 ^^^ 64) 0 = l
  start : word s (s.getReg .x4) 0 = r
  equal : label s r = label s l
  drawn : Span (s.getReg .x4) 64
  other : Span (s.getReg .x4 ^^^ 64) 64
  frame : Span node 64
  left : Span l 32
  right : Span r 32

theorem ReturningRight.pair (a : ReturningRight m s node l r) :
    ∃ t, Steps m.image s 25 25 t ∧ SiblingPair m s t node l r := by
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  obtain ⟨v,run,pc,keep,frame,draw,other,step,side,cursor⟩ :=
    resume code a.pc a.drawn (by rw [a.parent]; exact a.frame) a.other
  have read (q : Word) : v.getMem q = s.getMem q := congrFun keep.mem q
  rw [a.parent,a.step] at step side
  rw [first_eq,a.sibling] at cursor
  have d : FirstRight m v node l r := by
    refine ⟨pc,frame.trans a.parent,(keep.regs _ (by decide)).trans a.mode,
      step,side,cursor,?_,?_,?_,?_,?_,a.frame,a.left,a.right⟩
    · rw [draw,word,read]; exact a.start
    · rw [other,word,read]; exact a.sibling
    · rw [label,label,word,word,read,read]; exact a.equal
    · rw [draw]; exact a.drawn
    · rw [other]; exact a.other
  obtain ⟨t,test,b⟩ := d.pair
  refine ⟨t,run.trans test,b.pc,b.frame,b.mode,b.left,b.right,?_,b.cursor,
    fun q ne => (b.keep q ne).trans (read q),
    keep.regs.trans b.regs (fun _ h => h) (fun _ h => h)⟩
  rw [b.step,word,word,read]

structure EmptyParent (s : MachineState) (node up dest : Word) (p : Nat) : Prop where
  ports : TopHash.Ports s
  nonroot : node ≠ s.getReg .x6
  start : word s node 0 = dest
  finish : word s node 4 = dest
  parent : word s node 20 = up
  modulus : word s up 12 = divisor p
  fit : Fits p
  nodeSpan : TopHash.Span node 64
  upSpan : TopHash.Span up 64
  space : TopHash.Span dest 32
  before : node.toNat + 64 ≤ dest.toNat
  upBefore : up.toNat + 64 ≤ dest.toNat
  apart : up + 8 ≠ node + 24

theorem EmptyParent.prepare (a : EmptyParent s node up dest p)
    (b : SiblingPair m s t node l r) (left : TopHash.Span l 16) (right : TopHash.Span r 16) :
    TopHash.PairReady t ∧ Matched.Table t 0 p ∧ TopHash.slot t = dest ∧ TopHash.parent t = up := by
  have ports := a.ports
  have input : TopHash.Ports t := ⟨(b.regs _ (by decide)).trans ports.mode,
    (b.regs _ (by decide)).trans ports.src,(b.regs _ (by decide)).trans ports.bytes,
    (b.regs _ (by decide)).trans ports.dst,(b.regs _ (by decide)).trans ports.radix⟩
  have ne (d : Word) (h : d ≠ 24) : node + d ≠ node + 24 :=
    fun e => h ((BitVec.add_right_inj _).mp e)
  have first : node ≠ node + 24 := by simp
  have start : TopHash.start t = dest := by
    rw [TopHash.start,b.frame,b.keep _ first]
    have base := a.start
    rw [← first_eq,TopSeek.first] at base
    exact base
  have slot : TopHash.slot t = dest := by
    rw [TopHash.slot,b.frame,b.keep _ first]
    have endEq := a.finish
    change (extractWord32 (s.getMem (node + 0#64)) 1).zeroExtend 64 = dest at endEq
    rw [BitVec.add_zero] at endEq
    exact endEq
  have parent : TopHash.parent t = up := by
    rw [TopHash.parent,b.frame,b.keep _ (ne _ (by decide))]
    exact a.parent
  have nodeFrame : TopHash.Span (t.getReg .x4) 64 := b.frame.symm ▸ a.nodeSpan
  refine ⟨⟨input,?_,nodeFrame,b.left.symm ▸ left,b.right.symm ▸ right⟩,
    ⟨⟨nodeFrame,parent.symm ▸ a.upSpan,slot.symm ▸ a.space,?_,?_⟩,?_,?_,?_,a.fit,?_⟩,slot,parent⟩
  · rw [b.frame,b.regs .x6 (by decide)]; exact a.nonroot
  · rw [b.frame,slot]; exact a.before
  · rw [parent,slot]; exact a.upBefore
  · rw [b.frame,start]; exact a.before
  · rw [start]; exact a.space.align
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent,b.keep _ a.apart]
    exact a.modulus

structure LazyJoin (m : Mode) (h : Hash) (s t u : MachineState)
    (node up dest l r : Word) (p : Nat) : Prop where
  pc : u.pc = loc (seek m) 18
  frame : u.getReg .x4 = node
  mode : u.getReg .x7 = 0
  parent : field u 20 = up
  step : word u node 24 = 1
  cursor : word u node 28 = l + 32
  tree : u.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q : Word, q ≠ node → q ≠ node + 24 →
    (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) → (q.toNat < dest.toNat ∨ dest.toNat + 32 ≤ q.toNat) →
    u.getMem q = s.getMem q
  regs : RegsPreserved (scratch ++ Matched.changed) s u
  pair : SiblingPair m s t node l r
  matchRun : Steps m.image s 25 25 t
  run : Runs m h t u 47 194 1
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 p
  update : EmptyUpdate t u dest l r (parentAnswer h t) p

theorem ReturningRight.insert (a : ReturningRight m s node l r) (e : EmptyParent s node up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16) (h : Hash) :
    ∃ t u, Runs m h s u 72 219 1 ∧ LazyJoin m h s t u node up dest l r p := by
  obtain ⟨t,front,b⟩ := a.pair
  obtain ⟨ports,space,slot,parent⟩ := e.prepare b left right
  obtain ⟨u,run,pc,out⟩ := insert_empty b.pc b.mode ports space h
  have update := read_empty out slot b.left b.right ports.nodeFrame.lo
  have frame := (out.regs .x4 (by decide)).trans b.frame
  have low := e.nodeSpan.lo
  have high := e.nodeSpan.hi
  have before := e.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have read (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
      u.getMem (node+d) = t.getMem (node+d) := by
    have sum : (node+d).toNat = node.toNat + d.toNat := BitVec.toNat_add_of_lt (by omega)
    refine update.keep _ ?_ (.inr (by omega)) (.inl (by omega))
    rw [b.frame]
    intro eq
    rw [eq] at sum
    omega
  have cur := read 24 (by decide) (by decide)
  refine ⟨t,u,LeafAll.join (LeafAll.steps front) run,pc,frame,
    (out.regs _ (by decide)).trans b.mode,?_,?_,?_,?_,?_,
    b.regs.trans out.regs (by decide) (by decide),b,front,run,out,update⟩
  · rw [field,frame]
    change (extractWord32 (u.getMem (node+16)) 1).zeroExtend 64 = up
    rw [read 16 (by decide) (by decide)]
    rw [TopHash.parent,b.frame] at parent
    exact parent
  · change (extractWord32 (u.getMem (node+24)) 0).zeroExtend 64 = 1
    rw [cur]; exact b.step.trans a.step
  · change (extractWord32 (u.getMem (node+24)) 1).zeroExtend 64 = _
    rw [cur]; exact b.cursor
  · exact update.tree.trans (b.keep _ (e.nodeSpan.ne 24 0x2008 (by decide) (by decide)).symm)
  · intro q ne cur away far
    exact (update.keep q (by rw [b.frame]; exact ne) away far).trans (b.keep q cur)
end
section
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {k : Nat}

def leftWords : List Word := [0x48f450,0x48f450+8,0x48f450+16,0x48f450+24]

structure Pending128 (m : Mode) (h : Hash) (s u : MachineState) : Prop where
  step : word u (addr 128) 24 = 1
  cursor : word u (addr 128) 28 = 0
  start : word u (addr 256) 0 = 0x48f450
  finish : (extractWord32 (u.getMem (addr 256)) 1).toNat = 0x48f470
  record : ∃ t i, Runs m h s t (105+i) (252+i) 1 ∧ i ≤ 14 ∧ FirstPair m s t ∧
    JoinedRecord u 0x48f450 0x4bbb50 0x4bbcb8 (parentAnswer h t) 1

theorem FirstAscent.pending (a : FirstAscent m h s u) : Pending128 m h s u := by
  obtain ⟨v,first,frame,_,back⟩ := a.trace
  obtain ⟨t,i,_,path,le,pair,_,_,out⟩ := first.trace
  have start : TopHash.start v = 0x48f450 := by
    rw [TopHash.start,frame.frame]
    exact frame.start
  have slot := (empty_slot out).trans start
  have data := read_empty out slot pair.left pair.right (by rw [pair.frame]; decide)
  refine ⟨a.step,a.cursor,?_,?_,t,i,path,le,pair,data.record.move ?_⟩
  · rw [word,back.keep _ (by decide)]; exact frame.start
  · have last := data.finish
    rw [TopHash.slot,frame.frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at last
    rw [back.keep _ (by decide)]; exact last
  · intro q hq
    apply back.keep
    rintro rfl
    exact absurd hq (by decide)

theorem Pending128.move (a : Pending128 m h s u)
    (keep : ∀ q ∈ (addr 128 + 24) :: addr 256 :: leftWords, v.getMem q = u.getMem q) :
    Pending128 m h s v := by
  obtain ⟨t,i,path,le,pair,record⟩ := a.record
  have same := keep (addr 128 + 24) (by decide)
  have base := keep (addr 256) (by decide)
  refine ⟨?_,?_,?_,?_,t,i,path,le,pair,record.move ?_⟩
  · change (extractWord32 (v.getMem (addr 128 + 24)) 0).zeroExtend 64 = _
    rw [same]; exact a.step
  · change (extractWord32 (v.getMem (addr 128 + 24)) 1).zeroExtend 64 = _
    rw [same]; exact a.cursor
  · rw [← first_eq,first,base]; exact a.start
  · rw [base]; exact a.finish
  · intro q hq
    exact keep q (.tail _ (.tail _ hq))

theorem FourthSeek.pending (a : FourthSeek m h s v k) : Pending128 m h s v := by
  obtain ⟨x,u,w,_,_,_,_,_,_,third,_,entry,_,back,_,down⟩ := a.trace
  obtain ⟨y,asc,_,desc⟩ := third.path
  apply asc.pending.move
  intro q hq
  have safe : q ≠ addr 514 ∧ q ≠ addr 257 + 24 ∧ 0x2060 ≤ q.toNat ∧ q.toNat < 0x4bbe20 := by
    simp only [leftWords,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (congrFun down.mem q).trans ((back.keep q safe.1 safe.2.1).trans
    ((entry.keep q (.inr safe.2.2.1) (.inl safe.2.2.2)).trans (congrFun desc.mem q)))

theorem SecondInsertion.pending (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    Pending128 m h s u := by
  apply a.pending.move
  intro q hq
  have safe : fourthSafe q ∧ q ≠ addr 257 ∧ q.toNat < 0x48f7f8 := by
    simp only [leftWords,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold fourthSafe <;> decide
  exact b.keep q safe.1 safe.2.1 (.inl safe.2.2)

theorem SecondInsertion.returning (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    ReturningRight m u (addr 128) 0x48f450 0x48f7f8 := by
  have src := b.pending a
  obtain ⟨_,_,_,_,_,left⟩ := src.record
  have right := (read_empty b.inserted b.table.slot b.pair.left b.pair.right
    b.table.ready.nodeFrame.lo).record
  refine ⟨b.pc,b.mode,b.parent,src.step,?_,?_,right.zero.trans left.zero.symm,?_,?_,?_,?_,?_⟩
  · rw [b.frame]; exact src.start
  · rw [b.frame]; exact b.start
  · rw [b.frame]; unfold Span; decide
  · rw [b.frame]; unfold Span; decide
  all_goals unfold Span; decide
end
section
open Frames (addr)
open TopSeek
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat} {writes : List Word}

structure LiveHeap (s u : MachineState) (writes : List Word) : Prop where
  tree : u.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = s.getReg i
  keep : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 → q ∉ writes → u.getMem q = s.getMem q

def changes128 : List Word :=
  [addr 513,addr 256,addr 256 + 24,addr 128 + 24,addr 514,addr 257 + 24,addr 515,addr 257]

theorem SecondInsertion.live (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    LiveHeap s u changes128 := by
  refine ⟨b.tree.trans a.tree,?_,?_⟩
  · intro i hi
    refine (b.regs i hi).trans ?_
    rcases List.mem_cons.mp hi with rfl|rest
    · exact a.stack
    · exact a.regs i rest
  · intro q lo hi safe
    have ne (p : Word) (hp : p ∈ changes128) : q ≠ p := fun eq => safe (eq ▸ hp)
    exact (b.keep q ⟨.inr (by omega),.inl (by omega),ne _ (by decide),ne _ (by decide)⟩
      (ne _ (by decide)) (.inl (by omega))).trans
        (a.keep q ⟨lo,hi,ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩
          (ne _ (by decide)) (ne _ (by decide)))

theorem LiveHeap.join {node up dest l r : Word} {p : Nat}
    (live : LiveHeap s u writes) (j : LazyJoin m h u t v node up dest l r p)
    (high : 0xb2010 ≤ dest.toNat) : LiveHeap s v (node :: (node+24) :: writes) := by
  refine ⟨j.tree.trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact j.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (j.keep q safe.1 safe.2.1 (.inr (by omega)) (.inl (by omega))).trans
      (live.keep q lo hi safe.2.2)

theorem LiveHeap.zero {node : Word} (live : LiveHeap s u writes) (ret : AfterZero node u v)
    (span : TopHash.Span node 64) : LiveHeap s v ((node+24) :: writes) := by
  refine ⟨(ret.keep _ (span.ne 24 0x2008 (by decide) (by decide)).symm).trans live.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (live.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ret.regs _ (by decide)
  · intro q lo hi safe
    simp only [List.mem_cons,not_or] at safe
    exact (ret.keep q safe.1).trans (live.keep q lo hi safe.2)

theorem LiveHeap.descend (live : LiveHeap s u writes) (kept : Kept u v) :
    LiveHeap s v writes := by
  refine ⟨(congrFun kept.mem _).trans live.tree,?_,
    fun q lo hi ne => (congrFun kept.mem q).trans (live.keep q lo hi ne)⟩
  intro i hi
  refine Eq.trans ?_ (live.regs i hi)
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept.regs _ (by decide)

def untouched (writes : List Word) (q : Word) : Prop :=
  0x92040 ≤ q.toNat ∧ q.toNat < 0x9ee00 ∧ q ∉ addr 512 :: (addr 256+24) :: writes

theorem LiveHeap.installed (live : LiveHeap s u writes) (r : Loaded m h seed ra sp s)
    (link : 0xb2000 ∉ writes) :
    u.getReg .x6 = 0x92040 ∧ u.getReg .x2 = sp ∧ u.getMem 0xb2000 = ra ∧ TopHash.Ports u ∧
      ∃ x y, Frames.Heap 823 x y ∧ ∀ q, untouched writes q → u.getMem q = y.getMem q := by
  obtain ⟨_,_,z,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨x,y,heap,mem⟩ := record.snapshot.init
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : u.getReg i = z.getReg i :=
    (live.regs i (.tail _ hi)).trans (par.retained i hi)
  have ports := record.snapshot.ports
  refine ⟨(reg _ (by decide)).trans record.snapshot.root,(live.regs _ (by decide)).trans r.stack,
    (live.keep _ (by decide) (by decide) link).trans r.link,
    ⟨(reg _ (by decide)).trans ports.mode,(reg _ (by decide)).trans ports.src,
      (reg _ (by decide)).trans ports.bytes,(reg _ (by decide)).trans ports.dst,
      (reg _ (by decide)).trans ports.radix⟩,x,y,heap,?_⟩
  rintro q ⟨lo,hi,safe⟩
  simp only [List.mem_cons,not_or] at safe
  exact (live.keep q (by omega) (by omega) safe.2.2).trans
    ((par.keep q safe.1 safe.2.1).trans (mem q lo hi))

theorem live_word (mem : ∀ q, untouched writes q → u.getMem q = v.getMem q)
    (i off : Nat) (al : (addr i).toNat % 8 = 0)
    (safe : untouched writes (addr i + alignToDword (BitVec.ofNat 64 off))) :
    word u (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
  rw [← word_eq_getWord32 al,word,word,mem _ safe]
end
#print axioms SecondInsertion.live
#print axioms LiveHeap.join
#print axioms LiveHeap.zero
#print axioms LiveHeap.descend
#print axioms LiveHeap.installed
#print axioms live_word
end Alias29.U2752.HT3.Launch
