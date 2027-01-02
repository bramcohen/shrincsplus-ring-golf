import HT3Launch2752
import TopSeekPartner
import TopTwins
import HT3LaunchFourthStore2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LeafMark (Mode)
variable {m : Mode} {s t v : MachineState}

open TopTwins in
theorem empty_twins {im : Image} {base : Word} (layout : Layout s 0)
    (block : CodeAt im base TopTwins.code) (pc : s.pc = base) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s 4 4 t ∧ Exit s t 0 base := by
  have eq : s.getReg .x16 = s.getReg .x8 := BitVec.eq_of_toNat_eq (by simpa using layout.entries)
  have run := testSteps block pc
  rw [if_pos eq] at run
  let u := test.res.st.toState s (base+44)
  have regs : RegsPreserved [.x16,.x19,.x26] s u := SymState.regsPreserved rfl s _
  have frame : Frame u := by
    constructor <;> rw [regs .x4 (by decide)]
    exacts [layout.frame.aligned,layout.frame.room]
  obtain ⟨t,steps,out⟩ := frame.finish block rfl
  rw [regs .x7 (by decide),mode] at steps
  have same (p : Word) : u.getMem p = s.getMem p := rfl
  have stored : t.getMem (s.getReg .x4) = endWord s := by
    rw [out.mem,regs .x4 (by decide),if_pos rfl,endWord,endWord,
      regs .x4 (by decide),regs .x8 (by decide),same]
  refine ⟨t,run.trans steps,out.pc.trans (by rw [regs .x7 (by decide)]),
    regs.trans out.regs (by simp) (by simp),?_,?_,?_,
    u,.inl ⟨fun _ h => by omega,rfl,same⟩,out.regs _ (by decide),?_⟩
  · rw [out.cursor,regs .x7 (by decide),regs .x8 (by decide)]
  · rw [stored,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := layout.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [stored,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p ne
    rw [out.mem,regs .x4 (by decide),if_neg ne]

structure FirstRight (m : Mode) (v : MachineState) (par l r : Word) : Prop where
  pc : v.pc = loc (seek m) 24
  frame : v.getReg .x4 = par
  mode : v.getReg .x7 = 0
  step : v.getReg .x13 = 1
  side : v.getReg .x14 = 1
  cursor : v.getReg .x16 = l
  start : word v (v.getReg .x9) 0 = r
  sibling : word v (v.getReg .x8) 0 = l
  equal : label v r = label v l
  drawn : Span (v.getReg .x9) 64
  other : Span (v.getReg .x8) 64
  node : Span par 64
  left : Span l 32
  right : Span r 32

structure SiblingPair (m : Mode) (v w : MachineState) (par l r : Word) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = par
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = l
  right : w.getReg .x18 = r
  step : word w par 24 = word v par 24
  cursor : word w par 28 = l + 32
  keep : ∀ p, p ≠ par + 24 → w.getMem p = v.getMem p
  regs : RegsPreserved scratch v w

theorem FirstRight.pair {par l r : Word} (d : FirstRight m v par l r) :
    ∃ w, Steps m.image v 19 19 w ∧ SiblingPair m v w par l r := by
  have c : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  obtain ⟨x,row,atScan,b⟩ := TopSeek.range c d.pc d.other d.drawn
  have lazy : batch v = false := by rw [batch,d.mode]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have offset : displacement v = 0#64 := by rw [displacement,d.step]; rfl
  have pos : x.getReg .x20 = r := by
    rw [b.drawPtr,current,startAt,first_eq,d.start,offset,BitVec.add_zero]
  have stop : x.getReg .x22 = l + 32 := by
    rw [b.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,d.sibling,offset,BitVec.add_zero,d.side]
    rfl
  obtain ⟨y,read,here,keep,yp,_,side,cursor,draw,key,last⟩ :=
    scan c atScan (by rw [pos]; exact d.right)
  have frame := yp.trans (b.frame.trans d.frame)
  have p : slot y 0 = l := by
    rw [slot,cursor,b.cursor,d.cursor]
    exact BitVec.add_zero _
  have lim : MEMORY_BYTES < 2^32 := by decide
  have room := d.left.2
  have sum : (l+32).toNat = l.toNat + 32 := by
    have n : (32 : Word).toNat = 32 := rfl
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have more : Present y 0 := by
    rw [Present,p,last,stop]
    refine ⟨?_,d.left⟩
    rw [BitVec.ult,decide_eq_true_eq,sum]; omega
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,pos,p,label,label,word,word,MachineState.getMem,MachineState.getMem,keep.mem,b.mem]
    exact d.equal
  obtain ⟨w,test,dest,write,left,right⟩ := found c here
    (by rw [frame]; exact d.node) (n := 0) (fun i hi => by omega) more same
  rw [side,b.side,d.side,p,draw,pos] at left right
  have saved := write.stored
  rw [stateAddr,frame,p] at saved
  refine ⟨w,(row.trans read).trans test,dest,write.frame.trans frame,?_,left,right,?_,?_,?_,
    (b.toKept.trans keep).regs.trans write.regs (fun _ h => h) (fun _ h => h)⟩
  · exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((b.regs _ (by decide)).trans d.mode))
  · change (extractWord32 (w.getMem (par+24)) 0).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,keep.mem,b.mem]
    rfl
  · change (extractWord32 (w.getMem (par+24)) 1).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_same _ _).2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,sum]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · intro q hq
    rw [write.keep q (by rw [stateAddr,frame]; exact hq),MachineState.getMem,keep.mem,b.mem]
    rfl
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

def fourthSafe (p : Word) : Prop :=
  (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) ∧
  (p.toNat < 0x4bbf88 ∨ 0x4bbfa8 ≤ p.toNat) ∧ p ≠ addr 515 ∧ p ≠ addr 257 + 24

structure SecondPair (m : Mode) (h : Hash) (s v w : MachineState) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = addr 257
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = 0x4bbe20
  right : w.getReg .x18 = 0x4bbf88
  step : word w (addr 257) 24 = 1
  cursor : word w (addr 257) 28 = 0x4bbe40
  start : word w (addr 515) 0 = 0x4bbf88
  finish : (extractWord32 (w.getMem (addr 515)) 1).toNat = 0x4bbfa8
  third : ThirdRecord w (thirdAnswer h s)
  fourth : TipRecord w 0x4bbf88 (fourthAnswer h s)
  tree : w.getMem 0x2008 = v.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, w.getReg i = v.getReg i
  keep : ∀ p, fourthSafe p → w.getMem p = v.getMem p
  trace : ∃ u x y, Runs m h v u 68 215 1 ∧
    FreshEntry m h v u (addr 515) 0x4bbf88 (fourthAnswer h s) ∧
    Steps m.image u 4 4 x ∧ TopTwins.Exit u x 0 (seek m + 0x238) ∧
    Steps m.image x 6 6 y ∧ FirstRight m y (addr 257) 0x4bbe20 0x4bbf88 ∧
    Steps m.image y 19 19 w ∧ SiblingPair m y w (addr 257) 0x4bbe20 0x4bbf88

theorem SecondPair.marks (b : SecondPair m h s v t) :
    ∀ p, Retained.Bank p → t.getMem p = v.getMem p := by
  intro p bank
  have lo := bank.1
  apply b.keep
  refine ⟨.inr (by omega),.inr (by omega),?_,?_⟩ <;> rintro rfl <;> exact absurd lo (by decide)

theorem FourthSeek.second_pair (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ w, Runs m h v w 97 244 1 ∧ SecondPair m h s v w := by
  obtain ⟨u,path,e⟩ := a.entry r
  have tip := a.fresh r
  have mode := (e.regs .x7 (by decide)).trans a.mode
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := mode_twins m
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,run,out⟩ := empty_twins ready twins e.pc mode
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have keep (p : Word) (ne : p ≠ addr 515) : x.getMem p = u.getMem p := by
    rw [rest p (by rw [e.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  have back (p : Word) (ne : p ≠ addr 515)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbf88 ∨ 0x4bbfa8 ≤ p.toNat) :
      x.getMem p = v.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have parent : field x 20 = addr 257 := by
    rw [field,node,word,back _ (by decide) (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame] at q
    exact q
  have sib : x.getReg .x4 ^^^ 64 = addr 514 := by rw [node]; rfl
  obtain ⟨y,next,dest,kept,frame,draw,other,st,side,cursor⟩ := resume code here
    (by rw [node]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [sib]; unfold Span; decide)
  have step : word x (field x 20) 24 = 1 := by
    rw [parent,word,back _ (by decide) (by decide) (by decide)]
    exact a.step
  have same (p : Word) : y.getMem p = x.getMem p := congrFun kept.mem p
  have old := out.start
  rw [e.frame] at old
  rw [sib,first_eq,word,back _ (by decide) (by decide) (by decide)] at cursor
  rw [step] at st side
  have start : word y (addr 515) 0 = 0x4bbf88 := by
    rw [← first_eq,first,same,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame] at q
    exact q
  have d : FirstRight m y (addr 257) 0x4bbe20 0x4bbf88 := by
    refine ⟨dest,frame.trans parent,?_,st,side,cursor.trans a.start,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans mode)
    · rw [draw,node]; exact start
    · rw [other,sib,word,same,back _ (by decide) (by decide) (by decide)]
      exact a.start
    · rw [label,label,word,word,same,same,keep _ (by decide),
        back _ (by decide) (by decide) (by decide)]
      exact congrArg (BitVec.zeroExtend 64)
        (BitVec.eq_of_toNat_eq (e.record.label.trans a.record.label.symm))
    · rw [draw,node]; unfold Span; decide
    · rw [other,sib]; unfold Span; decide
    all_goals unfold Span; decide
  obtain ⟨w,compare,b⟩ := d.pair
  have read (p : Word) (ne : p ≠ addr 515) (cur : p ≠ addr 257 + 24) : w.getMem p = u.getMem p :=
    (b.keep p cur).trans ((same p).trans (keep p ne))
  have keptMem (p : Word) (safe : fourthSafe p) : w.getMem p = v.getMem p :=
    (read p safe.2.2.1 safe.2.2.2).trans (e.keep p safe.1 safe.2.1)
  refine ⟨w,LeafAll.join path (LeafAll.steps ((run.trans next).trans compare)),b.pc,b.frame,
    b.mode,b.left,b.right,?_,b.cursor,?_,?_,?_,?_,(read _ (by decide) (by decide)).trans e.tree,
    ?_,keptMem,u,x,y,path,e,run,out,next,d,compare,b⟩
  · rw [b.step,word,same,back _ (by decide) (by decide) (by decide)]
    exact a.step
  · rw [word,b.keep _ (by decide)]; exact start
  · have endEq := out.newEnd
    rw [e.frame,e.slot] at endEq
    rw [b.keep _ (by decide),same]; exact endEq
  · obtain ⟨val,left,right,lab,twin⟩ := a.record
    constructor <;> simp only [keptMem 0x4bbe20 (by unfold fourthSafe; decide),
      keptMem 0x4bbe28 (by unfold fourthSafe; decide),
      keptMem 0x4bbe30 (by unfold fourthSafe; decide),
      keptMem 0x4bbe38 (by unfold fourthSafe; decide)] <;> assumption
  · obtain ⟨lo,hi,val,left,right,lab,twin⟩ := e.record
    constructor <;> simp only [read 0x4bbf88 (by decide) (by decide),
      read (0x4bbf88+8) (by decide) (by decide),read (0x4bbf88+16) (by decide) (by decide),
      read (0x4bbf88+24) (by decide) (by decide)] <;> assumption
  · intro i hi
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (b.regs _ (by decide)).trans ((kept.regs _ (by decide)).trans
        ((out.regs _ (by decide)).trans (e.regs _ (by decide))))
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure SecondTable (w : MachineState) : Prop where
  ready : TopHash.PairReady w
  table : Matched.Table w 0 1
  parent : TopHash.parent w = addr 128
  start : TopHash.start w = 0x48f7f8
  slot : TopHash.slot w = 0x48f7f8
  header : TopHash.header w = 0x13200

theorem SecondPair.table (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) : SecondTable t := by
  obtain ⟨ref,_,_,ports,x,y,heap,keep⟩ := a.installed r
  have mem (p : Word) (safe : installedWord p ∧ p ≠ addr 514 ∧ fourthSafe p) :
      t.getMem p = y.getMem p :=
    (b.keep p safe.2.2).trans (keep p safe.1 safe.2.1 safe.2.2.2.2.2)
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off)) ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 514 ∧
        fourthSafe (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word t (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,mem _ safe]
  have get (off : Nat) := rd 257 off (by decide)
  have input : TopHash.Ports t := ⟨(b.regs _ (by decide)).trans ports.mode,
    (b.regs _ (by decide)).trans ports.src,(b.regs _ (by decide)).trans ports.bytes,
    (b.regs _ (by decide)).trans ports.dst,(b.regs _ (by decide)).trans ports.radix⟩
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [b.frame]; constructor <;> decide
  have ready : TopHash.PairReady t := by
    refine ⟨input,?_,node,?_,?_⟩
    · rw [b.frame,b.regs .x6 (by decide),ref]; decide
    · rw [b.left]; constructor <;> decide
    · rw [b.right]; constructor <;> decide
  have data := heap.readback 257 (by decide) (by decide)
  have list : ((Frames.lists 257).truncate 32).zeroExtend 64 = 0x48f7f8 := by decide +kernel
  have start : TopHash.start t = 0x48f7f8 := by
    rw [TopHash.start,b.frame]
    exact (get 0 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans list)
  have slot : TopHash.slot t = 0x48f7f8 := by
    rw [TopHash.slot,b.frame]
    exact (get 4 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans list)
  have parent : TopHash.parent t = addr 128 := by
    rw [TopHash.parent,b.frame]
    exact (get 20 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  refine ⟨ready,⟨⟨node,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,parent,start,slot,?_⟩
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [b.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [b.frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent]
    exact (rd 128 12 (by decide) (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)
  · rw [TopHash.header,b.frame,mem _ (by unfold installedWord thirdSafe fourthSafe; decide)]
    exact data.header

def tipValue (a : BitVec 256) : Nat :=
  a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120

private theorem limbs {l r : Word} {a : BitVec 256} (val : l.toNat + 2^64 * r.toNat = tipValue a) :
    l = BitVec.ofNat 64 (tipValue a) ∧ r = BitVec.ofNat 64 (tipValue a / 2^64) := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat,← val]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]
  · rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l.isLt,Nat.zero_add,
      Nat.mod_eq_of_lt r.isLt]

def pairPayload (tree lo₁ hi₁ lo₂ hi₂ : Word) : Nat → Word
  | 0 => 0x13200
  | 1 => tree
  | 2 => lo₁
  | 3 => hi₁
  | 4 => lo₂
  | 5 => hi₂
  | _ => 0

private theorem pair_payload (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (tab : SecondTable t) :
    TopHash.pairWords t = pairPayload (s.getMem 0x2008) (t.getMem 0x4bbe20) (t.getMem 0x4bbe28)
      (t.getMem 0x4bbf88) (t.getMem (0x4bbf88 + 8)) := by
  funext i
  match i with
  | 0 => exact tab.header
  | 1 => exact b.tree.trans a.tree
  | 2 | 3 => rw [TopHash.pairWords,b.left]; rfl
  | 4 | 5 => rw [TopHash.pairWords,b.right]; rfl
  | _+6 => rfl

def secondWords (h : Hash) (s : MachineState) :=
  let l := tipValue (thirdAnswer h s)
  let r := tipValue (fourthAnswer h s)
  pairPayload (s.getMem 0x2008) (BitVec.ofNat 64 l) (BitVec.ofNat 64 (l / 2^64))
    (BitVec.ofNat 64 r) (BitVec.ofNat 64 (r / 2^64))

theorem SecondPair.words (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (tab : SecondTable t) : TopHash.pairWords t = secondWords h s := by
  have l := limbs (a := thirdAnswer h s) b.third.value
  have r := limbs (a := fourthAnswer h s) b.fourth.value
  rw [pair_payload b a tab,l.1,l.2,r.1,r.2]
  rfl
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Frames (addr)
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem insert_empty {p : Nat} (pc : t.pc = loc (seek m) 99) (mode : t.getReg .x7 = 0)
    (ports : TopHash.PairReady t) (space : Matched.Table t 0 p) (h : Hash) :
    ∃ u, Runs m h t u 47 194 1 ∧ u.pc = loc (seek m) 18 ∧
      Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 p := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t v 43 190 1 := path
  have fresh : Matched.Fresh t v (parentAnswer h t) 0 p := Matched.fresh space saved
  have scan : v.pc = TopCombine.loc (LeafAll.caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,steps,done⟩ := empty_twins fresh.layout code.twins scan (fresh.mode.trans mode)
  have out := Matched.insert space fresh done
  refine ⟨u,LeafAll.join run (LeafAll.steps steps),?_,out⟩
  rw [out.pc,mode,Matched.destination,if_pos rfl]
  cases m <;> rfl

structure SecondRecord (u : MachineState) (a : BitVec 256) : Prop where
  value : (u.getMem 0x48f7f8).toNat + 2^64 * (u.getMem (0x48f7f8 + 8)).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  left : extractWord32 (u.getMem (0x48f7f8 + 16)) 0 = 0x4bbe20
  right : extractWord32 (u.getMem (0x48f7f8 + 16)) 1 = 0x4bbf88
  label : (extractWord32 (u.getMem (0x48f7f8 + 24)) 0).toNat = 0
  twin : extractWord32 (u.getMem (0x48f7f8 + 24)) 1 = 0

structure PairReturn (m : Mode) (v u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = loc (seek m) 18
  frame : u.getReg .x4 = addr 257
  mode : u.getReg .x7 = 0
  parent : field u 20 = addr 128
  step : word u (addr 257) 24 = 1
  cursor : word u (addr 257) 28 = 0x4bbe40
  start : word u (addr 257) 0 = 0x48f7f8
  finish : (TopHash.slot u).toNat = 0x48f818
  record : SecondRecord u a
  tree : u.getMem 0x2008 = v.getMem 0x2008
  regs : ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = v.getReg i
  keep : ∀ p, fourthSafe p → p ≠ addr 257 →
    (p.toNat < 0x48f7f8 ∨ 0x48f818 ≤ p.toNat) → u.getMem p = v.getMem p

structure SecondInsertion (m : Mode) (h : Hash) (s v t u : MachineState) : Prop
    extends PairReturn m v u (parentAnswer h t) where
  front : Runs m h v t 97 244 1
  pair : SecondPair m h s v t
  table : SecondTable t
  words : TopHash.pairWords t = secondWords h s
  run : Runs m h t u 47 194 1
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 1

theorem SecondInsertion.marks (b : SecondInsertion m h s v t u) :
    ∀ p, Retained.Bank p → u.getMem p = v.getMem p := by
  intro p bank
  have lo := bank.1
  refine b.keep p ⟨.inr (by omega),.inr (by omega),?_,?_⟩ ?_ (.inr (by omega)) <;>
    rintro rfl <;> exact absurd lo (by decide)

private theorem read_parent {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (pc : u.pc = loc (seek m) 18) (out : Matched.Inserted (LeafAll.caller m) t u a 0 1) :
    PairReturn m v u a := by
  have frame := (out.regs .x4 (by decide)).trans b.frame
  obtain ⟨x,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,rest⟩ := done.scan
  obtain ⟨y,parsed,slot,entry⟩ := fresh.saved
  have read (p : Word) (ne : p ≠ addr 257) : u.getMem p = x.getMem p := by
    rw [rest p (by rw [fresh.frame,b.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same p
    · omega
  have pos := slot.trans tab.slot
  have back (p : Word) (ne : p ≠ addr 257) (lo : 0x2060 ≤ p.toNat)
      (far : p.toNat < 0x48f7f8 ∨ 0x48f818 ≤ p.toNat) : u.getMem p = t.getMem p := by
    rw [read p ne,entry.mem p (by rw [pos]; exact far),parsed.mem p (.inr lo)]
  refine ⟨pc,frame,(out.regs _ (by decide)).trans b.mode,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [field,frame,word,back _ (by decide) (by decide) (by decide)]
    have q := tab.parent
    rw [TopHash.parent,b.frame] at q
    exact q
  · rw [word,back _ (by decide) (by decide) (by decide)]; exact b.step
  · rw [word,back _ (by decide) (by decide) (by decide)]; exact b.cursor
  · have start := out.startEq.trans tab.start
    rw [TopHash.start,frame] at start
    exact start
  · rw [out.endEq,tab.slot]; rfl
  · have val := entry.value
    have left := entry.left
    have right := entry.right
    have lab := entry.label
    have twin := entry.twin
    rw [pos] at val left right lab twin
    rw [b.left] at left
    rw [b.right] at right
    rw [Nat.mod_one] at lab
    constructor
    · rw [read _ (by decide),read _ (by decide)]; exact val
    · rw [read _ (by decide)]; exact left
    · rw [read _ (by decide)]; exact right
    · rw [read _ (by decide)]; exact lab
    · rw [read _ (by decide)]; exact twin
  · rw [read _ (by decide),entry.mem _ (.inl (by rw [pos]; decide)),parsed.tree,b.tree]
  · intro i hi
    refine Eq.trans ?_ (b.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)
  · intro p safe ne far
    rw [read p ne,entry.mem p (by rw [pos]; exact far),parsed.mem p safe.1,b.keep p safe]

theorem FourthSeek.second_insert (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ t u, Runs m h v u 144 438 2 ∧ SecondInsertion m h s v t u := by
  obtain ⟨t,path,b⟩ := a.second_pair r
  have tab := b.table a r
  have words := b.words a tab
  obtain ⟨u,run,pc,out⟩ := insert_empty b.pc b.mode tab.ready tab.table h
  exact ⟨t,u,LeafAll.join path run,read_parent b tab pc out,path,b,tab,words,run,out⟩
end
#print axioms insert_empty
#print axioms SecondInsertion.marks
#print axioms FourthSeek.second_insert
end Alias29.U2752.HT3.Launch
