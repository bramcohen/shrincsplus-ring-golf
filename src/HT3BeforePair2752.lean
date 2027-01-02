import HT3BeforeStatic2752
import TopSeekRows

set_option maxRecDepth 7500
set_option maxHeartbeats 1250000
namespace Alias29.U2752.HT3.Before
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (read w)
variable {s t u v : MachineState} {im : Image} {b ra : Word}

structure Counts where
  k : Nat
  r : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  left : k ≤ 7183
  right : r ≤ 7183
  four : a ≤ 1492
  five : b ≤ 1492
  six : c ≤ 1492
  seven : d ≤ 1492

variable {z : Counts}

def Counts.two (z : Counts) : Loop.Layout :=
  ⟨0x92080,0xc0000,z.k,0x1303c0,7183,0x92100,0x1d3d70,z.a,0x1ee110,z.b,
    by decide,by decide,by have := z.left; omega,by decide,
    by have := z.four; omega,by have := z.five; omega⟩

def Counts.three (z : Counts) : Loop.Layout :=
  ⟨0x920c0,0x13e438,z.r,0x1ae7f8,7183,0x92180,0x2084b0,z.c,0x222850,z.d,
    by decide,by decide,by have := z.right; omega,by decide,
    by have := z.six; omega,by have := z.seven; omega⟩

theorem Counts.leftSpace (z : Counts) : Loop.Bounds z.two 0x92040 524288 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x92080; decide,
    by change 0x92080%8=0 ∧ 0xc0000%8=0; decide,
    by change 0xc0000+32*(z.k+7183) ≤ 0x1303c0; have := z.left; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

theorem Counts.rightSpace (z : Counts) : Loop.Bounds z.three 0x92040 524288 :=
  ⟨by change _ ∧ _ ∧ _ ≤ 0x920c0; decide,
    by change 0x920c0%8=0 ∧ 0x13e438%8=0; decide,
    by change 0x13e438+32*(z.r+7183) ≤ 0x1ae7f8; have := z.right; omega,
    by unfold Uniform2752.JoinLabel.Fits; decide⟩

def Slots (s : MachineState) (d n : Nat) :=
  ∀ i < n, TopHash.Span (w (read s (d+4*i))) 32

structure Pending (s : MachineState) (z : Counts) : Prop where
  count : read s 0x92084 = 0xc0000+32*z.k
  used4 : read s 0x92134 = 0x1d3d70+4*z.a
  used5 : read s 0x92174 = 0x1ee110+4*z.b
  rows4 : Slots s 0x1d3d70 z.a
  rows5 : Slots s 0x1ee110 z.b

structure Incoming (s : MachineState) (z : Counts) : Prop extends Pending s z where
  frame : s.getReg .x4 = 0x920c0
  mode : s.getReg .x7 ≠ 0
  count3 : read s 0x920c4 = 0x13e438+32*z.r
  used6 : read s 0x921b4 = 0x2084b0+4*z.c
  used7 : read s 0x921f4 = 0x222850+4*z.d
  rows6 : Slots s 0x2084b0 z.c
  rows7 : Slots s 0x222850 z.d

theorem Initial.right (h : Initial s ra) (a : Incoming s z) :
    Loop.Input z.three 0x92040 524288 s := by
  have f := h.staticWords
  exact ⟨z.rightSpace,a.frame,by rw [a.frame,h.control.root]; decide,a.mode,h.control.ports,
    Nat.succ_pos _,f.start3,a.count3,f.kids3,f.parent3,f.modulus,f.out3,h.empty3,f.stop3,
    f.out6,a.used6,f.out7,a.used7,a.rows6,a.rows7⟩

theorem Headers.left (f : Headers s) (h : Control s ra) (a : Pending s z)
    (frame : s.getReg .x4 = 0x92080) (mode : s.getReg .x7 ≠ 0) :
    Loop.Input z.two 0x92040 524288 s :=
  ⟨z.leftSpace,frame,by rw [frame,h.root]; decide,mode,h.ports,
    Nat.succ_pos _,f.start2,a.count,f.kids2,f.parent2,f.modulus,f.out2,f.empty2,f.stop2,
    f.out4,a.used4,f.out5,a.used5,a.rows4,a.rows5⟩
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (Items read w survivors)
open TopCombine (loc)
variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {ys : Items} {c : ExecCost} {n : Nat}

structure AtTwo (s : MachineState) (ra : Word) (z : Counts) (n : Nat) : Prop where
  control : Control s ra
  headers : Headers s
  pending : Pending s z
  frame : s.getReg .x4 = 0x92080
  mode : s.getReg .x7 = 1
  used : read s 0x920f4 = 0x1ae7f8+4*n
  right : Last.ListData s 0x1ae7f8 n
  size : n ≤ 7183

def Outside (s t : MachineState) :=
  ∀ q, 0x2060 ≤ q → q%4=0 → q+4 ≤ 2^24 → q ≠ 0x920c4 → q ≠ 0x920ec → q ≠ 0x920f4 →
    (q < 0x13e438 ∨ 0x1b5834 ≤ q) → read t q = read s q

theorem Outside.headers (h : Outside s t) (v : Headers s) : Headers t := by
  have ok : ∀ q ∈ fixed, 0x2060 ≤ q ∧ q%4=0 ∧ q+4 ≤ 2^24 ∧
      q ≠ 0x920c4 ∧ q ≠ 0x920ec ∧ q ≠ 0x920f4 ∧ q < 0x13e438 := by decide
  apply v.move
  intro q mem
  obtain ⟨lo,al,hi,e,f,g,lt⟩ := ok q mem
  exact h q lo al hi e f g (.inl lt)

theorem Outside.pending (h : Outside s t) (v : Pending s z) : Pending t z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.count
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.used4
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.used5
  · intro i lt
    have := z.four
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.rows4 i lt
  · intro i lt
    have := z.five
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.rows5 i lt

private theorem combine (x y : Word)
    (lo : (extractWord32 x 0).toNat = (extractWord32 y 0).toNat)
    (hi : (extractWord32 x 1).toNat = (extractWord32 y 1).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

theorem Outside.link (h : Outside s t) : t.getMem 0xb2000 = s.getMem 0xb2000 :=
  combine _ _
    (h 0xb2000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0xb2004 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem transfer (h : Initial s ra) (v : Incoming s z)
    (out : Loop.Batch im b z.three 0x92040 524288 s t ys c) :
    t.pc = loc b 141 ∧ AtTwo t ra z (survivors ys).length ∧ Outside s t := by
  have mem : Outside s t := fun q lo al hi e f g apart =>
    out.unchanged q ⟨al,hi⟩ (.inr lo) e f g apart
  have kept : ∀ r ∈ stable, r ∉ TopCombine.scratch ++ Loop.changed := by decide
  have control := h.control.move (fun r hr => out.regs r (kept r hr)) mem.link
  have different : w (z.three.f-64) ≠ t.getReg .x6 := by
    rw [control.root]
    change 0x92080#64 ≠ 0x92040#64
    decide
  have pc := out.pc
  have mode := out.mode
  rw [if_neg different] at pc mode
  refine ⟨?_,⟨control,mem.headers h.staticWords,mem.pending v.toPending,
    out.cursor,mode,out.used,(Last.child out z.rightSpace.aligned.2).1,
    (TopBatch.survivors_length ys).trans out.size⟩,mem⟩
  rw [pc,TopBatch.seek,loc,loc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (read w read_congr)
variable {s t u v : MachineState} {im : Image} {b ra : Word}
open TopSeek (field)

variable {z : Counts} {n : Nat}

def total (s : MachineState) : Word :=
  ((w (read s 0x9212c) - w (read s 0x92100)) +
    (w (read s 0x9216c) - w (read s 0x92140))) >>> (5 : Nat)

def Closed (s : MachineState) (z : Counts) :=
  z.k = 7183 ∨ (read s 0x9209c = 0 ∧ (total s).toNat ≤ (w (read s 0x92098)).toNat)

theorem Outside.closed (h : Outside s t) (a : Closed s z) : Closed t z := by
  have keep (q : Nat) (ok : 0x2060 ≤ q ∧ q%4=0 ∧ q < 0x92200 ∧
      q ≠ 0x920c4 ∧ q ≠ 0x920ec ∧ q ≠ 0x920f4) : read t q = read s q :=
    h _ ok.1 ok.2.1 (by omega) ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2 (by omega)
  unfold Closed total at *
  rw [keep 0x9209c (by decide),keep 0x9212c (by decide),keep 0x92100 (by decide),
    keep 0x9216c (by decide),keep 0x92140 (by decide),keep 0x92098 (by decide)]
  exact a

theorem keptOutside (e : TopSeek.Kept s t) : Outside s t :=
  fun q _ _ _ _ _ _ _ => read_congr e.mem q

theorem AtTwo.move (a : AtTwo s ra z n) (e : TopSeek.Kept s t)
    (frame : t.getReg .x4 = s.getReg .x4) : AtTwo t ra z n := by
  have mem := keptOutside e
  have regs : ∀ r ∈ stable, r ∉ TopSeek.scratch := by decide
  refine ⟨a.control.move (fun r hr => e.regs r (regs r hr)) mem.link,
    mem.headers a.headers,mem.pending a.pending,frame.trans a.frame,
    (e.regs _ (by decide)).trans a.mode,(read_congr e.mem _).trans a.used,
    ⟨a.right.align,a.right.bound,?_⟩,a.size⟩
  intro i lt
  rw [read_congr e.mem]
  exact a.right.slots i lt

theorem AtTwo.word (a : AtTwo s ra z n) (off : Nat) :
    field s off = w (read s (0x92080+off)) := by
  rw [field,a.frame]
  exact Loop.field _ 0x92080 (by decide) (by decide) _

theorem AtTwo.children (a : AtTwo s ra z n) (e : TopSeek.Children s t) :
    (t.getReg .x8 = 0x92100 ∧ t.getReg .x9 = 0x92140) ∨
    (t.getReg .x8 = 0x92140 ∧ t.getReg .x9 = 0x92100) := by
  have kids : field s 16 = 0x92100 := (a.word 16).trans (congrArg w a.headers.kids2)
  have bit : (field s 24 &&& (1 : Word)) = BitVec.setWidth 64 (BitVec.ofBool ((field s 24).getLsbD 0)) :=
    BitVec.and_one_eq_setWidth_ofBool_getLsbD
  rw [e.partner,e.drawn,TopSeek.other,TopSeek.draw,kids,TopSeek.offset,TopSeek.side,bit]
  cases (field s 24).getLsbD 0 <;> decide

theorem AtTwo.draw (a : AtTwo s ra z n) (e : TopSeek.Children s t)
    (bound : (total s).toNat ≤ (w (read s 0x92098)).toNat) :
    TopSeek.Span (t.getReg .x8) 64 ∧ TopSeek.Span (t.getReg .x9) 64 ∧ TopSeek.done t = true := by
  have sum : TopSeek.total t = total s := by
    have assoc (x y z : Word) : x + y - z = x + (y - z) := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have left (off : Nat) : TopSeek.word t 0x92100 off = w (read s (0x92100+off)) :=
      (Loop.field t 0x92100 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    have right (off : Nat) : TopSeek.word t 0x92140 off = w (read s (0x92140+off)) :=
      (Loop.field t 0x92140 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    unfold TopSeek.total TopSeek.complete TopSeek.startAt total
    rw [TopSeek.first_eq,TopSeek.first_eq]
    rcases a.children e with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,left 44,left 0,right 44,right 0,assoc]
    · rw [x,y,left 44,left 0,right 44,right 0,assoc,BitVec.add_comm]
  have done : TopSeek.done t = true := by
    rw [TopSeek.done,sum,e.step,a.word,BitVec.ult,decide_eq_false (Nat.not_lt.mpr bound)]
    rfl
  rcases a.children e with ⟨x,y⟩|⟨x,y⟩ <;>
    exact ⟨by rw [x]; unfold TopSeek.Span; decide,by rw [y]; unfold TopSeek.Span; decide,done⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (read w small)
open TopCombine (loc)
variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {n : Nat} {init before : MachineState}

def dispatch (z : Counts) := if z.k = 7183 then 4 else 25

theorem AtTwo.full (a : AtTwo s ra z n) : TopSeek.full s = true ↔ z.k = 7183 := by
  have e : TopSeek.field s 4 = w (0xc0000+32*z.k) := (a.word 4).trans (congrArg w a.pending.count)
  have f : TopSeek.field s 8 = w 0xf81e0 := (a.word 8).trans (congrArg w a.headers.limit2)
  have := z.left
  rw [TopSeek.full,e,f,BitVec.ult,small (by omega),small (by decide),Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem AtTwo.noTip (a : AtTwo s ra z n) : TopSeek.tip s ≠ true := by
  have kids : TopSeek.field s 16 = 0x92100 := (a.word 16).trans (congrArg w a.headers.kids2)
  rw [TopSeek.tip,kids]
  decide

theorem AtTwo.endDraw (a : AtTwo s ra z n) (code : Matched.Blocks im b)
    (pc : s.pc = TopSeek.loc (loc b 141) 6) (cur : read s 0x9209c = 0)
    (bound : (total s).toNat ≤ (w (read s 0x92098)).toNat) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = loc b 300 ∧ AtTwo t ra z n ∧ TopSeek.Kept s t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.join code.scan pc (by rw [a.frame]; unfold TopSeek.Span; decide)
  have idle : TopSeek.live s = false := by
    have val : TopSeek.field s 28 = 0 := (a.word 28).trans (congrArg w cur)
    rw [TopSeek.live,val]; decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,a.mode]; decide
  simp only [TopSeek.joinCost,TopSeek.joinPC,idle,mode,Bool.false_eq_true,if_false,if_true] at x here
  obtain ⟨p,q,done⟩ := a.draw e bound
  obtain ⟨t,y,pc',row,_⟩ := TopSeek.batch_draw code.scan here p q
  rw [if_pos done] at y pc'
  have frame := e.frame
  rw [if_pos (by simp [mode])] at frame
  have keep := e.toKept.trans row.toKept
  refine ⟨t,x.trans y,?_,a.move keep (row.frame.trans frame),keep⟩
  rw [pc',TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl

theorem seek (a : AtTwo s ra z n) (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (closed : Closed s z) :
    ∃ t, Steps im s (dispatch z) (dispatch z) t ∧ t.pc = loc b 300 ∧
      AtTwo t ra z n ∧ TopSeek.Kept s t := by
  obtain ⟨u,st,here,frame,keep⟩ := TopSeek.seek code.scan pc
    (by rw [a.frame]; unfold TopSeek.Span; decide)
  have diff : TopSeek.root s ≠ true := by rw [TopSeek.root,a.frame,a.control.root]; decide
  rw [TopSeek.seekCost,if_neg diff] at st
  rw [TopSeek.seekPC,if_neg diff] at here
  by_cases eq : z.k = 7183
  · rw [if_pos (a.full.mpr eq)] at st here
    rw [dispatch,if_pos eq]
    refine ⟨u,st,?_,a.move keep frame,keep⟩
    rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  rw [if_neg (mt a.full.mp eq)] at st here
  rw [if_neg a.noTip] at here
  obtain ⟨cur,limit⟩ := ((keptOutside keep).closed closed).resolve_left eq
  obtain ⟨t,y,next,two,e⟩ := (a.move keep frame).endDraw code here cur limit
  rw [dispatch,if_neg eq]
  exact ⟨t,st.trans y,next,two,keep.trans e⟩

theorem AtTwo.installed (a : AtTwo s ra z n) (heap : Frames.Heap 823 init before) :
    Last.Installed before s ra n ∧ Loop.Input z.two 0x92040 524288 s := by
  refine ⟨⟨a.frame,a.control.root,a.control.link,?_,a.used,a.right⟩,
    a.headers.left a.control a.pending a.frame (by rw [a.mode]; decide)⟩
  have f := (Before.headers heap).1
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact a.headers.root.trans f.root.symm
  · exact a.headers.start2.trans f.start2.symm
  · exact a.headers.out2.trans f.out2.symm
  · exact a.headers.stop2.trans f.stop2.symm
  · exact a.headers.out3.trans f.out3.symm
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OracleComp
open TopBatch (Items w survivors)
open TopCombine (loc)
variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {n : Nat} {init before : MachineState}
variable {ys : Items} {c : ExecCost}

def front (z : Counts) := Loop.budget z.three 7183 + dispatch z

structure Handoff (im : Image) (b ra : Word) (z : Counts) (s t : MachineState)
    (ys : Items) (c : ExecCost) : Prop extends AtTwo t ra z (survivors ys).length where
  pc : t.pc = loc b 300
  blocks : c.blocks ≤ 7183
  calls : c.calls = c.blocks
  price : c.cycles = c.steps + 147*c.blocks
  path : ∃ u d, Loop.Batch im b z.three 0x92040 524288 s u ys d ∧
    Steps im u (dispatch z) (dispatch z) t ∧ TopSeek.Kept u t ∧
    c = d.add ⟨dispatch z,dispatch z,0,0⟩

theorem Handoff.inputs (a : Handoff im b ra z s t ys c) :
    Loop.Input z.two 0x92040 524288 t ∧
      Last.Context t z.two ra 0x1ae7f8 (survivors ys).length :=
  ⟨a.headers.left a.control a.pending a.frame (by rw [a.mode]; decide),
    ⟨rfl,le_rfl,a.control.root,a.control.link,a.headers.root,a.headers.out3,a.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,a.right⟩⟩

theorem Handoff.keygen (a : Handoff Keygen.Image2752.image 0x1148 0x1020 z s t ys c)
    (heap : Frames.Heap 823 init before) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel t)).compressions
      ≤ 7186 := by
  obtain ⟨fields,h⟩ := a.toAtTwo.installed heap
  exact Last.keygen_bound heap fields a.pc h hash fuel

private theorem target (code : Matched.Blocks im b) (h : Initial s ra) (a : Incoming s z)
    (closed : Closed s z) (w : MachineState × Items) :
    ∃ t, ∀ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c →
      Steps im w.1 (dispatch z) (dispatch z) t ∧
      Handoff im b ra z s t w.2 (c.add ⟨dispatch z,dispatch z,0,0⟩) := by
  by_cases possible : ∃ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c
  · obtain ⟨_,out⟩ := possible
    obtain ⟨here,two,mem⟩ := transfer h a out
    obtain ⟨t,steps,pc,live,keep⟩ := seek two code here (mem.closed closed)
    refine ⟨t,fun c run => ⟨steps,live,pc,?_,?_,?_,w.1,c,run,steps,keep,rfl⟩⟩
    · exact run.blocks
    · exact run.calls
    · simp only [ExecCost.add,Nat.add_zero,run.cycles]
      omega
  · exact ⟨w.1,fun c run => False.elim (possible ⟨c,run⟩)⟩

theorem handoff (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Initial s ra) (a : Incoming s z) (closed : Closed s z) :
    Last.Reports im s (front z) (Handoff im b ra z s) := by
  obtain ⟨eval,sim⟩ := Last.batch code pc (h.right a)
  choose next post using target code h a closed
  let after : MachineState × Items → MachineState × Items := fun x => (next x,x.2)
  refine ⟨_,SimRun.then_steps_var (M := dispatch z) (SimRun.map after sim) ?_⟩
  rintro t _ c ⟨w,⟨rfl,out⟩,rfl⟩ _
  obtain ⟨st,res⟩ := post w c out
  exact ⟨_,_,_,le_rfl,st,rfl,res⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopBatch (Items w survivors)
open TopCombine (loc)
variable {s t u v : MachineState} {im : Image} {b ra : Word}
open Keygen.RootPackets (Pair Nodes)

variable {z : Counts} {n : Nat}

def limit (z : Counts) := front z + Last.limit z.two 7183

theorem max_left (z : Counts) (h : n ≤ 7183) : Last.limit z.two n ≤ Last.limit z.two 7183 := by
  have := Nat.mul_le_mul_right z.two.cap (show 8*n+6 ≤ 8*7183+6 by omega)
  unfold Last.limit Last.rootCost
  omega

structure Exit (im : Image) (b ra : Word) (z : Counts) (s t : MachineState)
    (x : Option Pair) (c : ExecCost) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  status : t.getReg .x10 = if x.isSome then 1 else 0
  nodes : Nodes t (x.getD (0,0))
  blocks : c.blocks ≤ 14366
  calls : c.calls = c.blocks
  price : c.cycles = c.steps + 147*c.blocks
  path : ∃ u ys a d, Handoff im b ra z s u ys a ∧
    Last.Exit im b ra z.two 524288 (survivors ys).length u t x d ∧ c = a.add d

private theorem continueAt (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (s : MachineState) (ra : Word) (z : Counts) (w : MachineState × Items) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ c, Handoff im b ra z s w.1 w.2 c →
      SimRun im w.1 tree (Last.limit z.two 7183)
        (Last.Exit im b ra z.two 524288 (survivors w.2).length w.1) := by
  by_cases ok : ∃ c, Handoff im b ra z s w.1 w.2 c
  · obtain ⟨_,out⟩ := ok
    obtain ⟨h,ctx⟩ := out.inputs
    obtain ⟨tree,sim⟩ := Last.reach code ret out.pc h ctx
    exact ⟨tree,fun _ _ => sim.conseq (max_left z out.size) (fun _ _ _ post _ => post)⟩
  · exact ⟨pure none,fun c out => False.elim (ok ⟨c,out⟩)⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Initial s ra) (a : Incoming s z) (closed : Closed s z) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun im s tree (limit z) (Exit im b ra z s) := by
  obtain ⟨eval,sim⟩ := handoff code pc h a closed
  choose next valid using continueAt code ret s ra z
  have both := SimRun.bind (ideal₂ := next) (m₂ := Last.limit z.two 7183)
    (P₂ := fun u w _ => Last.Exit im b ra z.two 524288 (survivors w.2).length u) sim
    (by rintro _ w c ⟨rfl,out⟩ _; exact valid w c out)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro t x _ ⟨u,w,c,d,⟨_,first⟩,_,last,_,rfl⟩ _
  have lo := first.blocks
  have hi : d.blocks ≤ 7183 := last.blocks
  refine ⟨last.pc,last.status,last.nodes,?_,?_,?_,u,w.2,c,d,first,last,rfl⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,first.calls,last.calls]
  · simp only [ExecCost.add,first.price,last.price]; omega

theorem signer (pc : s.pc = 0x5cb8) (h : Initial s 0x1010) (a : Incoming s z)
    (closed : Closed s z) : ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun Signer.image s tree (limit z) (Exit Signer.image 0x5808 0x1010 z s) :=
  reach Matched.signer TopCall.signer pc h a closed
end
#print axioms reach
#print axioms signer
end Alias29.U2752.HT3.Before
