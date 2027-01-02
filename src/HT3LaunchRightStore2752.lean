import HT3Launch2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (divisor)
open TopSeek
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t : MachineState}

private def visible (p : Word) :=
  (0x96000 ≤ p.toNat ∧ p.toNat < 0x96018) ∨
  (0x9a040 ≤ p.toNat ∧ p.toNat < 0x9a080)

private def room (s : MachineState) (j : Nat) :=
  (word s (addr j) 4).ult (word s (addr j) 8) = true

private structure Layout (s : MachineState) : Prop where
  frame : s.getReg .x4 = addr 256
  ref : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 = 0
  ports : TopHash.Ports s
  step : word s (addr 256) 24 = 1
  cursor : word s (addr 256) 28 = 0
  left : word s (addr 256) 16 = addr 512
  space : room s 256
  child : room s 513
  tip : word s (addr 513) 16 = 0
  triple : word s (addr 513) 40 = 0x80048
  par : word s (addr 513) 20 = addr 256
  start : word s (addr 513) 0 = 0x4bbcb8
  stop : word s (addr 513) 4 = 0x4bbcb8
  header : s.getMem (addr 513 + 32) = 0x13100
  modulus : word s (addr 256) 12 = divisor 1

private theorem layout (q : Loaded m h seed ra sp s) : Layout s := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,parent⟩ := q.trace
  obtain ⟨a,v,heap,mem⟩ := record.snapshot.init
  have keep (p : Word) (safe : visible p) : s.getMem p = v.getMem p := by
    refine (parent.keep p ?_ ?_).trans (mem p ?_ ?_)
    · rintro rfl
      exact absurd safe (by unfold visible; decide)
    · rintro rfl
      exact absurd safe (by unfold visible; decide)
    · unfold visible at safe; omega
    · unfold visible at safe; omega
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : visible (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word s (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe]
  have par := heap.readback 256 (by decide) (by decide)
  have tip := heap.readback 513 (by decide) (by decide)
  have full (i : Nat) (lo : 1 ≤ i) (hi : i < 824) (al : (addr i).toNat % 8 = 0)
      (start : visible (addr i + alignToDword (BitVec.ofNat 64 4)))
      (stop : visible (addr i + alignToDword (BitVec.ofNat 64 8)))
      (fits : (((Frames.lists i).truncate 32).zeroExtend 64).ult
        (((Frames.limit i (Frames.lists i)).truncate 32).zeroExtend 64) = true) :
      room s i := by
    have x := heap.readback i lo hi
    rw [room,rd i 4 al start,rd i 8 al stop]
    change ((v.getWord32 (addr i + 4)).zeroExtend 64).ult
      ((v.getWord32 (addr i + 8)).zeroExtend 64) = true
    rw [x.finish,x.limit,fits]
  have ports := record.snapshot.ports
  refine ⟨parent.frame,(parent.retained _ (by decide)).trans record.snapshot.root,parent.mode,
    ⟨(parent.retained _ (by decide)).trans ports.mode,(parent.retained _ (by decide)).trans ports.src,
     (parent.retained _ (by decide)).trans ports.bytes,(parent.retained _ (by decide)).trans ports.dst,
     (parent.retained _ (by decide)).trans ports.radix⟩,parent.step,parent.cursor,?_,?_,?_,?_,?_,?_,
     ?_,?_,?_,?_⟩
  · exact (rd 256 16 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.left)
  · exact full 256 (by decide) (by decide) (by decide) (by unfold visible; decide)
      (by unfold visible; decide) (by decide +kernel)
  · exact full 513 (by decide) (by decide) (by decide) (by unfold visible; decide)
      (by unfold visible; decide) (by decide +kernel)
  · exact (rd 513 16 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) tip.left)
  · exact (rd 513 40 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (tip.triple (by decide)))
  · exact (rd 513 20 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) tip.parent)
  · rw [word,parent.keep _ (by decide) (by decide)]
    exact record.sibling
  · rw [word,parent.keep _ (by decide) (by decide)]
    exact record.siblingEnd
  · exact (keep _ (by unfold visible; decide)).trans tip.header
  · exact (rd 256 12 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)

private theorem visit {im : Image} {b x : Word} {j : Nat} (code : CodeAt im b TopSeek.code)
    (pc : s.pc = b) (ptr : s.getReg .x4 = addr j) (ref : s.getReg .x6 = 0x92040)
    (nr : addr j ≠ 0x92040) (span : Span (addr j) 64)
    (ok : room s j) (left : word s (addr j) 16 = x) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc b (if x == 0 then 65 else 6) ∧
      t.getReg .x4 = addr j ∧ Kept s t := by
  have hf : root s = false := by rw [root,ptr,ref]; exact beq_eq_false_iff_ne.mpr nr
  have free : TopSeek.full s = false := by
    unfold room at ok
    rw [TopSeek.full,field,field,ptr,ok]
    rfl
  obtain ⟨t,run,here,pos,keep⟩ := TopSeek.seek code pc (ptr.symm ▸ span)
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run here
  rw [tip,field,ptr,left] at here
  exact ⟨t,run,here,pos.trans ptr,keep⟩

private theorem descend {im : Image} {b : Word} (c : CodeAt im b TopSeek.code)
    (pc : s.pc = b) (q : Layout s) :
    ∃ t, Steps im s 24 24 t ∧ t.pc = loc b 65 ∧ t.getReg .x4 = addr 513 ∧ Kept s t := by
  obtain ⟨u,seek₁,here,ptr,keep⟩ := visit c pc q.frame q.ref (by decide)
    (by unfold Span; decide) q.space q.left
  have atJoin : u.pc = loc b 6 := here
  obtain ⟨v,run,next,out⟩ := TopSeek.join c atJoin (by rw [ptr]; unfold Span; decide)
  have same (i : Nat) : field u i = word s (addr 256) i := by
    rw [field,ptr,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  have empty : TopSeek.live u = false := by rw [TopSeek.live,same,q.cursor]; rfl
  have lazy : batch u = false := by rw [batch,keep.regs _ (by decide),q.mode]; rfl
  have target := out.frame
  simp only [joinCost,joinPC,empty,lazy,Bool.false_eq_true,Bool.false_or,if_false]
    at run next target
  rw [draw,same,same,q.left,q.step] at target
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  have preserved := keep.trans out.toKept
  have child : room v 513 := by
    unfold room word MachineState.getMem
    rw [preserved.mem]
    exact q.child
  have leaf : word v (addr 513) 16 = 0 := by
    rw [word,MachineState.getMem,preserved.mem]
    exact q.tip
  obtain ⟨t,seek₂,dest,tipPtr,last⟩ := visit c next (j := 513) target
    ((preserved.regs _ (by decide)).trans q.ref) (by decide)
    (by unfold Span; decide) child leaf
  exact ⟨t,(seek₁.trans run).trans seek₂,dest,tipPtr,preserved.trans last⟩

def rightPC : Mode → Word | .keygen => 0x1480 | .sign => 0x5b40

structure RightTip (m : Mode) (s t : MachineState) : Prop where
  pc : t.pc = rightPC m
  frame : t.getReg .x4 = addr 513
  triple : TopHash.triple t = 0x80048
  header : TopHash.header t = 0x13100
  nonce : TopHash.nonce t = 0
  parent : TopHash.parent t = addr 256
  start : TopHash.start t = 0x4bbcb8
  slot : TopHash.slot t = 0x4bbcb8
  modulus : TopHash.modulus t = divisor 1
  ready : TopHash.TipReady t
  space : TopHash.Space t
  kept : Kept s t

theorem Loaded.right_tip (r : Loaded m h seed ra sp s) :
    ∃ t, Steps m.image s 24 24 t ∧ RightTip m s t := by
  have c : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  have q := layout r
  obtain ⟨t,run,pc,ptr,k⟩ := descend c r.pc q
  have same (p : Word) : t.getMem p = s.getMem p := congrFun k.mem p
  have triple : TopHash.triple t = 0x80048 := by
    rw [TopHash.triple,ptr,same]; exact q.triple
  have parent : TopHash.parent t = addr 256 := by
    rw [TopHash.parent,ptr,same]; exact q.par
  have slot : TopHash.slot t = 0x4bbcb8 := by
    rw [TopHash.slot,ptr,same]; exact q.stop
  have start : TopHash.start t = 0x4bbcb8 := by
    rw [TopHash.start,ptr,same]; exact q.start
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [ptr]; constructor <;> decide
  have ready : TopHash.TipReady t := by
    refine ⟨⟨(k.regs _ (by decide)).trans q.ports.mode,(k.regs _ (by decide)).trans q.ports.src,
      (k.regs _ (by decide)).trans q.ports.bytes,(k.regs _ (by decide)).trans q.ports.dst,
      (k.regs _ (by decide)).trans q.ports.radix⟩,node,?_⟩
    rw [triple]; constructor <;> decide
  refine ⟨t,run,pc.trans (by cases m <;> rfl),ptr,triple,?_,?_,parent,start,slot,?_,ready,
    ⟨node,?_,?_,?_,?_⟩,k⟩
  · rw [TopHash.header,ptr,same,q.header]
  · change (TopHash.slot t - TopHash.start t) >>> (5 : Nat) = 0
    rw [slot,start,BitVec.sub_self]
    rfl
  · rw [TopHash.modulus,parent,same]
    exact q.modulus
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [ptr,slot]; decide
  · rw [parent,slot]; decide
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u : MachineState}

def rightWords (s : MachineState) : Nat → Word
  | 0 => 0x13100 ||| (s.getMem 0x80058 <<< (40 : Nat)) |||
      (s.getMem 0x80070 <<< (41 : Nat)) ||| (s.getMem 0x80088 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | 2 => s.getMem 0x80048
  | 3 => s.getMem 0x80050
  | 4 => s.getMem 0x80060
  | 5 => s.getMem 0x80068
  | 6 => s.getMem 0x80078
  | 7 => s.getMem 0x80080
  | _ => 0

def rightAnswer (h : Hash) (s : MachineState) := h (TopHash.packet (rightWords s))

theorem RightTip.words (r : RightTip m s t) : TopHash.tipWords t = rightWords s := by
  have mem (p : Word) : t.getMem p = s.getMem p := congrFun r.kept.mem p
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,r.header,r.nonce,r.triple,mem,mem,mem]
    rfl
  | 1 => exact mem _
  | 2 | 3 | 4 | 5 | 6 | 7 => rw [TopHash.tipWords,r.triple,mem]; rfl
  | _+8 => rfl

structure RightEntry (m : Mode) (s u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = seek m + 0x238
  frame : u.getReg .x4 = addr 513
  slot : u.getReg .x8 = 0x4bbcb8
  cursor : u.getReg .x16 = 0x4bbcb8
  value : (u.getMem 0x4bbcb8).toNat + 2^64 * (u.getMem 0x4bbcc0).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  label : (extractWord32 (u.getMem 0x4bbcd0) 0).toNat = 0
  twin : extractWord32 (u.getMem 0x4bbcd0) 1 = 0
  stack : u.getReg .x2 = s.getReg .x2
  keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
    (p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) → u.getMem p = s.getMem p

private theorem record {a : BitVec 256} (r : RightTip m s t) (pc : u.pc = rightPC m + 308)
    (saved : TopHash.Saved t u a 0 0 1) : RightEntry m s u a := by
  obtain ⟨v,out,slot,e⟩ := saved
  have pos := slot.trans r.slot
  have start : TopHash.start v = 0x4bbcb8 := by
    rw [TopHash.start,out.regs _ (by decide),r.frame,out.mem _ (.inr (by decide))]
    have old := r.start
    rw [TopHash.start,r.frame] at old
    exact old
  have val := e.value
  have lab := e.label
  have twin := e.twin
  rw [pos] at val lab twin
  rw [Nat.mod_one] at lab
  refine ⟨pc.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans r.frame),
    e.out.trans pos,e.scan.trans start,val,lab,twin,
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (r.kept.regs _ (by decide))),?_⟩
  intro p away far
  exact (e.mem p (by rw [pos]; exact far)).trans
    ((out.mem p away).trans (congrFun r.kept.mem p))

theorem Loaded.right_entry (q : Loaded m h seed ra sp s) :
    ∃ u, Runs m h s u 86 233 1 ∧ RightEntry m s u (rightAnswer h s) ∧
      ∃ t, Steps m.image s 24 24 t ∧ RightTip m s t ∧ Runs m h t u 62 209 1 ∧
        TopHash.Saved t u (rightAnswer h s) 0 0 1 := by
  obtain ⟨t,steps,r⟩ := q.right_tip
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := r.ready.saved code r.pc r.space (m := 1) (by unfold Fits; decide) r.modulus
  rw [r.words,r.nonce] at sim
  obtain ⟨u,path,here,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a 0 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t u 62 209 1 := path
  exact ⟨u,LeafAll.join (LeafAll.steps steps) run,record r here saved,t,steps,r,run,saved⟩
end
#print axioms RightTip.words
#print axioms Loaded.right_entry
end Alias29.U2752.HT3.Launch
