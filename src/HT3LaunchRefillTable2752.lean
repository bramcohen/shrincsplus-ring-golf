import HT3LaunchDrain2752
import HT3LaunchGroupSide2752
import HT3LaunchRefilled2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
section
open ShrincsGolf RiscvZkvm.Rv64
variable {m : Mode} {h : Hash} {u v : MachineState}
  {j : Nat} {d r : Word}

structure LeftReturn (m : Mode) (u : MachineState) (j : Nat) (d r : Word) : Prop where
  pc : u.pc = loc (seek m) 18
  mode : u.getReg .x7 = 0
  frame : u.getReg .x4 = addr (2*j)
  parent : field u 20 = addr j
  step : word u (addr j) 24 = 2
  drawn : word u (addr (2*j)) 0 + 32 = d
  other : word u (addr (2*j+1)) 0 = r
  left : slotOK d
  right : slotOK r
  bounds : 2 ≤ j ∧ j < 412

structure LeftCompared (m : Mode) (u v : MachineState) (j : Nat) (d r : Word) : Prop where
  frame : v.getReg .x4 = addr j
  mode : v.getReg .x7 = 0
  regs : RegsPreserved scratch u v
  keep : ∀ q, q ≠ addr j+24 → v.getMem q = u.getMem q
  outcome :
    (label u d = label u r ∧ v.pc = loc (seek m) 99 ∧ v.getReg .x17 = d ∧ v.getReg .x18 = r ∧
      word v (addr j) 24 = 2 ∧ word v (addr j) 28 = r+32) ∨
    (label u d ≠ label u r ∧ v.pc = seek m ∧ word v (addr j) 24 = 3 ∧ word v (addr j) 28 = 0)

theorem LeftReturn.compare (a : LeftReturn m u j d r) :
    ∃ v, Steps m.image u 25 25 v ∧ LeftCompared m u v j d r := by
  have code := seek_code m
  obtain ⟨lo,hi⟩ := a.bounds
  have span (k : Nat) (l : 1 ≤ k) (h : k < 824) : Span (addr k) 64 :=
    ⟨(frame_bounds l h).1.align,(frame_bounds l h).1.hi⟩
  have node := span j (by omega) (by omega)
  have sib : u.getReg .x4 ^^^ 64 = addr (2*j+1) := by
    rw [a.frame]; exact (siblings ⟨j,hi⟩).1
  have left : Span d 32 := ⟨a.left.2.2,(slot_span a.left).hi⟩
  have right : Span r 32 := ⟨a.right.2.2,(slot_span a.right).hi⟩
  have child : Span (u.getReg .x4) 64 := by rw [a.frame]; exact span _ (by omega) (by omega)
  have other : Span (u.getReg .x4 ^^^ 64) 64 := by rw [sib]; exact span _ (by omega) (by omega)
  obtain ⟨p,up,pc,old,frame,draw,opp,step,side,cursor⟩ :=
    resume code a.pc child (by rw [a.parent]; exact node) other
  rw [a.parent,a.step] at step side
  rw [sib,first_eq,a.other] at cursor
  have lazy : batch p = false := by rw [batch,old.regs _ (by decide),a.mode]; rfl
  obtain ⟨x,row,here,b⟩ := TopSeek.range code pc (by rw [opp]; exact other) (by rw [draw]; exact child)
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row here
  have offset : displacement p = 32#64 := by rw [displacement,step]; rfl
  have pos : x.getReg .x20 = d := by
    rw [b.drawPtr,current,startAt,first_eq,draw,a.frame,offset,word,MachineState.getMem,old.mem]
    exact a.drawn
  have stop : x.getReg .x22 = r+32 := by
    rw [b.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,opp,sib,offset,side,word,MachineState.getMem,old.mem]
    rw [show TopSeek.side 2 <<< (5 : Nat) = 0#64 from rfl,BitVec.add_zero]
    exact congrArg (· + (32 : Word)) a.other
  obtain ⟨y,load,test,copy,yp,st,bit,cur,drawPtr,key,last⟩ := scan code here (by rw [pos]; exact left)
  have frameEq := yp.trans (b.frame.trans (frame.trans a.parent))
  have count := st.trans (b.step.trans step)
  have base := cur.trans (b.cursor.trans cursor)
  have bound := last.trans stop
  have first : slot y 0 = r := by rw [slot,base]; exact BitVec.add_zero _
  have endEq : slot y 1 = r+32 := by rw [slot,base]; rfl
  have kept := (old.trans b.toKept).trans copy
  have lim := a.right.2.1
  have sum : (r+32).toNat = r.toNat+32 := by
    have n : (32 : Word).toNat = 32 := rfl
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have present : Present y 0 := by
    rw [Present,first,bound]
    refine ⟨?_,right⟩
    rw [BitVec.ult,decide_eq_true_eq,sum]; omega
  have same : y.getReg .x21 = label y (slot y 0) ↔ label u d = label u r := by
    rw [key,pos,first,label,label,word,word,MachineState.getMem,MachineState.getMem,
      kept.mem,b.mem,old.mem]
    rfl
  have run := (up.trans row).trans load
  by_cases hit : label u d = label u r
  · obtain ⟨v,tail,here,out,lft,rgt⟩ := found code test (by rw [frameEq]; exact node)
      (n := 0) (fun _ h => by omega) present (same.mpr hit)
    rw [bit,b.side,side,first,drawPtr,pos] at lft rgt
    have stored := out.stored
    rw [stateAddr,frameEq,first] at stored
    have regs : RegsPreserved scratch u v := kept.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
    refine ⟨v,run.trans tail,out.frame.trans frameEq,(regs _ (by decide)).trans a.mode,
      regs,?_,.inl ⟨hit,here,lft,rgt,?_,?_⟩⟩
    · intro q ne
      exact (out.keep q (by rw [stateAddr,frameEq]; exact ne)).trans (congrFun kept.mem q)
    · change (extractWord32 (v.getMem (addr j+24)) 0).zeroExtend 64 = 2
      rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,kept.mem]
      exact a.step
    · change (extractWord32 (v.getMem (addr j+24)) 1).zeroExtend 64 = _
      rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,sum]
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have skipped : Skipped y 1 := by
    intro i h
    have eq : i = 0 := by omega
    subst i
    exact ⟨present,fun e => hit (same.mp e)⟩
  obtain ⟨v,tail,here,out,_⟩ := exhausted_range code test (by rw [frameEq]; exact node)
    skipped (by rw [endEq,bound]; simp [BitVec.ult])
  have stored := out.stored
  rw [stateAddr,frameEq,incWord,count] at stored
  have regs : RegsPreserved scratch u v :=
    kept.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨v,run.trans tail,out.frame.trans frameEq,(regs _ (by decide)).trans a.mode,
    regs,?_,.inr ⟨hit,here,?_,?_⟩⟩
  · intro q ne
    exact (out.keep q (by rw [stateAddr,frameEq]; exact ne)).trans (congrFun kept.mem q)
  · change (extractWord32 (v.getMem (addr j+24)) 0).zeroExtend 64 = 3
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]; rfl
  · change (extractWord32 (v.getMem (addr j+24)) 1).zeroExtend 64 = 0
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {h : Hash} {s z y u v t : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k j : Nat} {w : List Word} {a d r : Word}

theorem Appended.left_return (b : Appended m h s u v y w (2*j) a d 1) (lo : 2 ≤ j)
    (step : word y (addr j) 24 = 2) (other : word y (addr (2*j+1)) 0 = r) (hr : slotOK r) :
    LeftReturn m y j d r := by
  have bound := b.offer.input.bounds.2
  refine ⟨b.pc,b.mode,b.frame,?_,step,?_,other,b.offer.input.high,hr,lo,by omega⟩
  · rw [b.parent,show 2*j/2 = j by omega]
  · have count := b.offer.input.entries
    have n : (32 : Word).toNat = 32 := rfl
    rw [b.start]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,n,Nat.mod_eq_of_lt (by omega)]
    omega

theorem LeftCompared.live (b : LeftCompared m y t j d r) (heap : LiveHeap s y w)
    (changed : addr j+24 ∈ w) (low : addr j+24 ≠ 0x2008) : LiveHeap s t w := by
  refine ⟨(b.keep _ low.symm).trans heap.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (heap.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.regs _ (by decide)
  · intro q lo hi ne
    exact (b.keep q (by rintro rfl; exact ne changed)).trans (heap.keep q lo hi ne)

def refilledWrites := addr 512 :: renewed

structure Compared256 (m : Mode) (h : Hash) (s z y t : MachineState) (k : Nat) : Prop where
  source : Refilled m h s z y k
  run : Steps m.image y 25 25 t
  result : LeftCompared m y t 256 0x4bbb70 0x4bbcb8
  start : word t (addr 256) 0 = 0x48f450
  finish : (word t (addr 256) 4).toNat = 0x48f470
  leftEnd : (word t (addr 512) 4).toNat = 0x4bbb90
  right : word t (addr 513) 0 = 0x4bbcb8
  leftLabel : label t 0x4bbb70 = 0
  live : LiveHeap s t refilledWrites
  marks : ∀ q, Retained.Bank q → t.getMem q = z.getMem q

theorem Refilled.compare (a : Refilled m h s z y k) :
    ∃ t, Compared256 m h s z y t k := by
  obtain ⟨u,v,_,back,_,_,_,_,out⟩ := a.trace
  obtain ⟨p,q,_,retry,_,_,advance,_,kept⟩ := back.trace
  have left := out.left_return (j := 256) (by decide) a.step a.right (by unfold slotOK; decide)
  obtain ⟨t,steps,b⟩ := left.compare
  have same : t.getMem (addr 256) = p.getMem (addr 256) :=
    (b.keep _ (by decide)).trans ((out.preserved.keep _ (by decide) (by decide) (by decide)).trans
      ((congrFun kept.mem _).trans (advance.keep _ (by decide))))
  refine ⟨t,a,steps,b,?_,?_,?_,?_,?_,b.live out.live (by unfold refilledWrites; decide) (by decide),?_⟩
  · rw [← first_eq,first,same]; exact retry.start
  · change ((extractWord32 (t.getMem (addr 256)) 1).zeroExtend 64).toNat = _
    rw [same]; exact retry.finish
  · rw [word,b.keep _ (by decide)]; exact out.finish
  · rw [word,b.keep _ (by decide)]; exact a.right
  · rw [label,word,b.keep _ (by decide)]; exact out.label
  · intro q bank
    exact (b.keep q (by rintro rfl; exact absurd bank.1 (by decide))).trans (a.marks q bank)

theorem Compared256.outcome (b : Compared256 m h s z y t k) :
    (label t 0x4bbcb8 = 0 ∧ t.pc = loc (seek m) 99 ∧
      t.getReg .x17 = 0x4bbb70 ∧ t.getReg .x18 = 0x4bbcb8 ∧
      word t (addr 256) 24 = 2 ∧ word t (addr 256) 28 = 0x4bbcd8) ∨
    (label t 0x4bbcb8 ≠ 0 ∧ Seeking m s t refilledWrites 256 ∧
      word t (addr 256) 24 = 3 ∧ word t (addr 256) 28 = 0) := by
  have l : label y 0x4bbb70 = 0 := by
    have eq := b.leftLabel
    rw [label,word,b.result.keep _ (by decide)] at eq
    exact eq
  have e : label t 0x4bbcb8 = label y 0x4bbcb8 := by
    rw [label,word,b.result.keep _ (by decide)]; rfl
  rcases b.result.outcome with ⟨same,hit⟩ | ⟨diff,pc,step,cur⟩
  · exact .inl ⟨e.trans (same.symm.trans l),hit⟩
  · exact .inr ⟨fun h => diff (l.trans (h.symm.trans e)),
      ⟨pc,b.result.frame,b.result.mode,by unfold refilledWrites; decide,b.live⟩,step,cur⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
variable {m : Mode} {h : Hash} {s z y t : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure Pair256 (m : Mode) (t : MachineState) : Prop where
  pc : t.pc = loc (seek m) 99
  frame : t.getReg .x4 = addr 256
  mode : t.getReg .x7 = 0
  left : t.getReg .x17 = 0x4bbb70
  right : t.getReg .x18 = 0x4bbcb8
  step : word t (addr 256) 24 = 2
  cursor : word t (addr 256) 28 = 0x4bbcd8
  start : TopHash.start t = 0x48f450
  slot : TopHash.slot t = 0x48f470
  parent : TopHash.parent t = addr 128
  header : TopHash.header t = 0x3200
  ready : TopHash.PairReady t
  table : Matched.Table t 1 1

theorem Compared256.table (b : Compared256 m h s z y t k) (r : Loaded m h seed ra sp s)
    (same : label t 0x4bbcb8 = 0) : Pair256 m t := by
  obtain ⟨_,pc,left,right,step,cursor⟩ := b.outcome.resolve_right (fun miss => miss.1 same)
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := b.live.installed r (by unfold refilledWrites; decide)
  have frame := b.result.frame
  have node := heap.readback 256 (by decide) (by decide)
  have parent : TopHash.parent t = addr 128 := by
    rw [TopHash.parent,frame]
    exact (live_word mem 256 20 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have start : TopHash.start t = 0x48f450 := by
    rw [TopHash.start,frame]; exact b.start
  have slot : TopHash.slot t = 0x48f470 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,frame]; exact b.finish
  have span : TopHash.Span (t.getReg .x4) 64 := by rw [frame]; constructor <;> decide
  refine ⟨pc,frame,b.result.mode,left,right,step,cursor,start,slot,parent,?_,
    ⟨ports,?_,span,?_,?_⟩,⟨⟨span,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩⟩
  · rw [TopHash.header,frame,mem _ (by unfold untouched refilledWrites; decide)]
    exact node.header
  · rw [frame,ref]; decide
  · rw [left]; constructor <;> decide
  · rw [right]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; decide
  · rw [TopHash.modulus,parent]
    exact (live_word mem 128 12 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)

theorem Compared256.branches (b : Compared256 m h s z y t k) (r : Loaded m h seed ra sp s) :
    (label t 0x4bbcb8 = 0 ∧ Pair256 m t) ∨
    (label t 0x4bbcb8 ≠ 0 ∧ Seeking m s t refilledWrites 256 ∧ DrawRow t 256 ∧
      word t (addr 256) 24 = 3 ∧ word t (addr 256) 28 = 0) := by
  rcases b.outcome with ⟨hit,_⟩ | ⟨miss,seek,step,cursor⟩
  · exact .inl ⟨hit,b.table r hit⟩
  refine .inr ⟨miss,seek,?_,step,cursor⟩
  apply draw_row seek r (by decide) (by decide)
    (by unfold untouched refilledWrites; decide) (by unfold untouched refilledWrites; decide)
  rw [b.finish]
  decide +kernel
end
#print axioms Compared256.table
#print axioms Compared256.branches
end Alias29.U2752.HT3.Launch.Group
