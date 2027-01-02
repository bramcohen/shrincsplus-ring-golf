import HT3FrameInstall2752

/-! Initialize all 823 frame records in heap order, then install the
root registers for seek. Both callers use this exact program. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

abbrev beginHeap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.c 0x92040#64), r6 := (.c 0x92040#64), r8 := (.c 1#64), r9 := (.c 0xc0000#64), r13 := (.c 1#64), r14 := (.c 8#64) }, [], []⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem beginHeap : (symRun {} (part 0 7) (pc 0) 7) = some beginHeap.res := by rfl
abbrev checkDepth.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x13) (.c 1#64))
  ⟨⟨{ RegFile.init with r15 := e0 }, [], []⟩, (.ite .ne (.reg .x8) e0 (.c 0x102c#64) (.c 0x1024#64)), .branch, 2, 2⟩
theorem checkDepth : (symRun {} (part 7 2) (pc 7) 2) = some checkDepth.res := by rfl
abbrev newDepth.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.reg .x15), r14 := (.bin .add (.reg .x14) (.c 0xffffffffffffffff#64)) }, [], []⟩, (.c 0x102c#64), .fuel, 2, 2⟩
theorem newDepth : (symRun {} (part 9 2) (pc 9) 2) = some newDepth.res := by rfl
abbrev seek.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x6), r7 := (.c 0#64), r26 := (.c 0#64), r27 := (.c 131#64), r28 := (.c 0x9edc0#64) }, [], []⟩, (.c 0x1200#64), .fuel, 6, 6⟩
theorem seek : (symRun {} (part 122 6) (pc 122) 6) = some seek.res := by rfl

def origin (j : Nat) := w (2 ^ Nat.log2 j)
def level (j : Nat) := 8#64 - w (Nat.log2 j)

def lists : Nat → Word
  | 0 => 0xc0000
  | j+1 => advance j (lists j)

/-- x13 starts at 1, and doubles exactly at a power of two. Only
internal nodes read the level. The decrement at 512 wraps. -/
private theorem depths : ∀ i : Fin 823,
    let j := i.val
    let d := origin j <<< (1 : Nat)
    if w (j+1) = d then origin (j+1) = d ∧ level (j+1) = level j + (-1#64)
    else origin (j+1) = origin j ∧ level (j+1) = level j := by
  decide +kernel

variable {s t u : MachineState} {j : Nat}

private theorem depth (hp : s.pc = pc 7) (hj : j < 823)
    (ix : s.getReg .x8 = w (j+1)) (head : s.getReg .x13 = origin j)
    (lev : s.getReg .x14 = level j) :
    ∃ t k, Steps program s k k t ∧ k ≤ 4 ∧ t.pc = pc 11 ∧
      t.getReg .x13 = origin (j+1) ∧ t.getReg .x14 = level (j+1) ∧
      RegsPreserved [.x13,.x14,.x15] s t ∧ t.mem = s.mem := by
  let v := checkDepth.res.toState s
  have start : Steps program s 2 2 v :=
    symRun_sound checkDepth (here 7 2 (by decide)) s hp True.intro
  have vp : v.pc = if w (j+1) = origin j <<< (1 : Nat) then pc 9 else pc 11 := by
    change (if s.getReg .x8 != (s.getReg .x13 <<< (1 : Nat)) then pc 11 else pc 9) = _
    rw [ix, head]
    simp only [bne_iff_ne]
    split_ifs <;> first | rfl | contradiction
  have fact : (if w (j+1) = origin j <<< (1 : Nat)
      then origin (j+1) = origin j <<< (1 : Nat) ∧ level (j+1) = level j + (-1#64)
      else origin (j+1) = origin j ∧ level (j+1) = level j) := depths ⟨j,hj⟩
  by_cases cross : w (j+1) = origin j <<< (1 : Nat)
  · rw [if_pos cross] at vp fact
    have run : Steps program v 2 2 (newDepth.res.toState v) :=
      symRun_sound newDepth (here 9 2 (by decide)) v vp True.intro
    refine ⟨_,_,start.trans run,by decide,rfl,?_,?_,?_,rfl⟩
    · change s.getReg .x13 <<< (1 : Nat) = _
      rw [head, fact.1]
    · change s.getReg .x14 + (-1#64) = _
      rw [lev, fact.2]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [if_neg cross] at vp fact
    exact ⟨_,_,start,by decide,vp,head.trans fact.1.symm,lev.trans fact.2.symm,
      SymState.regsPreserved (st := checkDepth.res.st) rfl s _,rfl⟩

def scratch : List Reg := [.x4,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21]

/-- At the top of the loop, j slots are complete. The current index
is j+1. The depth registers still describe the preceding index. -/
structure Cursor (j : Nat) (s : MachineState) : Prop where
  atPC : s.pc = nextPC (j+1)
  frame : s.getReg .x4 = addr (j+1)
  index : s.getReg .x8 = w (j+1)
  list : s.getReg .x9 = lists (j+1)
  head : s.getReg .x13 = origin j
  height : s.getReg .x14 = level j

def field (j : Nat) (off old : Word) := word j (lists j) (origin j) (level j) off old

theorem iteration (cur : Cursor j s) (hj : j < 823) :
    ∃ t k c, Steps program s k c t ∧ k ≤ c ∧ c ≤ 74 ∧ Cursor (j+1) t ∧
      RegsPreserved scratch s t ∧
      ∀ off, t.getMem (addr (j+1) + off) =
        field (j+1) off (s.getMem (addr (j+1) + off)) := by
  have hp := cur.atPC
  rw [nextPC,if_pos (by omega)] at hp
  obtain ⟨u,l,dep,lc,up,head,lev,ur,um⟩ := depth hp hj cur.index cur.head cur.height
  have ui := (ur .x8 (by decide)).trans cur.index
  obtain ⟨v,b,row,bc,vp,m,cap,vr,vm⟩ := rows up (by omega) (by omega) ui
  have same (r : Reg) (hr : r ∉ [.x13,.x14,.x15,.x16,.x17,.x18]) : v.getReg r = s.getReg r :=
    (vr r (by simp at hr ⊢; tauto)).trans (ur r (by simp at hr ⊢; tauto))
  obtain ⟨t,k,c,run,kc,cc,tp,base,ix,ptr,tr,tm⟩ :=
    installRow vp (by omega : j+1 < 824) ((same .x4 (by decide)).trans cur.frame)
      ((same .x8 (by decide)).trans cur.index) ((same .x9 (by decide)).trans cur.list)
      ((vr .x13 (by decide)).trans head) ((vr .x14 (by decide)).trans lev) m cap
  refine ⟨t,_,_,dep.trans (row.trans run),by omega,by omega,
    ⟨tp,base,ix,?_,(tr .x13 (by decide)).trans ((vr .x13 (by decide)).trans head),
      (tr .x14 (by decide)).trans ((vr .x14 (by decide)).trans lev)⟩,?_,?_⟩
  · rw [lists]
    exact ptr
  · intro r hr
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (tr r (by simp; tauto)).trans (same r (by simp; tauto))
  · intro off
    rw [tm,field]
    simp only [MachineState.getMem,vm,um]

def base (j : Nat) := 0x92000 + 64*j

private theorem unchanged (j : Nat) (off old : Word) (ho : 64 ≤ off.toNat) :
    field j off old = old := by
  unfold field word links common
  have ne (k : Word) (hk : k.toNat < 64) : off ≠ k := by rintro rfl; omega
  simp only [if_neg (ne 0#64 (by decide)), if_neg (ne 8#64 (by decide)),
    if_neg (ne 16#64 (by decide)), if_neg (ne 24#64 (by decide)), if_neg (ne 32#64 (by decide)),
    if_neg (ne 40#64 (by decide)), if_neg (ne 48#64 (by decide)), if_neg (ne 56#64 (by decide)),
    ite_self]

private theorem frame (hj : j < 824)
    (mem : ∀ off, t.getMem (addr j + off) = field j off (s.getMem (addr j + off)))
    (a : Word) (outside : a.toNat < base j ∨ base (j+1) ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  let off := a - addr j
  have eq : a = addr j + off := by
    unfold off
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  have ho : 64 ≤ off.toNat := by
    by_contra! small
    have he := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,addr_nat (by omega)] at he
    unfold base at outside
    omega
  rw [eq,mem,unchanged _ _ _ ho]

private theorem loc {i : Nat} (hi : i < 824) (off : Word) (ho : off.toNat < 64) :
    base i ≤ (addr i + off).toNat ∧ (addr i + off).toNat < base (i+1) := by
  rw [BitVec.toNat_add,addr_nat (by omega)]
  unfold base
  omega

/-- Only the 64-byte frame interval can change. Every doubleword
within the interval is specified, including each unwritten half. -/
structure Heap (j : Nat) (s t : MachineState) : Prop where
  outside : ∀ a : Word, (a.toNat < base 1 ∨ base (j+1) ≤ a.toNat) → t.getMem a = s.getMem a
  fieldAt : ∀ i, 1 ≤ i → i ≤ j → ∀ off : Word, off.toNat < 64 →
    t.getMem (addr i + off) = field i off (s.getMem (addr i + off))

private theorem loop (start : Cursor 0 s) (hj : j ≤ 823) :
    ∃ t k c, Steps program s k c t ∧ k ≤ c ∧ c ≤ 74*j ∧ Cursor j t ∧
      RegsPreserved scratch s t ∧ Heap j s t := by
  induction j with
  | zero =>
    exact ⟨s,0,0,.refl _,le_rfl,le_rfl,start,.refl _ _,fun _ _ => rfl,
      fun i hi h _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨u,k,c,run,kc,cc,cur,regs,heap⟩ := ih (by omega)
    obtain ⟨v,l,d,step,ld,dc,next,keep,mem⟩ := iteration cur hj
    have outside := frame (by omega : j+1 < 824) mem
    refine ⟨_,_,_,run.trans step,by omega,by omega,next,
      fun r hr => (keep r hr).trans (regs r hr),?_,?_⟩
    · intro a ha
      unfold base at ha
      rw [outside _ (by unfold base; omega), heap.outside _ (by unfold base; omega)]
    · intro i lo hi off ho
      have range := loc (by omega : i < 824) off ho
      by_cases current : i = j+1
      · subst i
        rw [mem,heap.outside _ (.inr range.1)]
      · unfold base at range
        rw [outside _ (by unfold base; omega),heap.fieldAt i lo (by omega) off ho]


def clobber := scratch ++ [.x6,.x7,.x26,.x27,.x28]

/-- The first seek starts at the root with batch mode off. The control
pointer, state base, HASH port registers and all memory outside the
initialized frames survive. -/
structure Exit (startPC : Word) (s t : MachineState) : Prop where
  pc : t.pc = startPC + 512
  root : t.getReg .x4 = 0x92040
  start : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  cursor : t.getReg .x9 = lists 824
  saved : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = 0x9edc0
  kept : RegsPreserved clobber s t
  heap : Heap 823 s t

private theorem init (hp : s.pc = 0x1000) :
    ∃ t k c, Steps program s k c t ∧ k ≤ c ∧ c ≤ 60915 ∧ Exit 0x1000 s t := by
  let u := beginHeap.res.toState s
  have start : Steps program s 7 7 u :=
    symRun_sound beginHeap (here 0 7 (by decide)) s hp True.intro
  have cur : Cursor 0 u := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,k,c,steps,kc,cc,done,kept,heap⟩ := loop cur (j := 823) le_rfl
  have vp : v.pc = pc 122 := done.atPC
  have last : Steps program v 6 6 (seek.res.toState v) :=
    symRun_sound seek (here 122 6 (by decide)) v vp True.intro
  have root : v.getReg .x6 = 0x92040 := kept .x6 (by decide)
  refine ⟨_,_,_,start.trans (steps.trans last),by omega,by omega,
    rfl,root,root,rfl,done.list,rfl,rfl,rfl,?_,heap.outside,heap.fieldAt⟩
  intro r hr
  have h : r ∉ scratch := fun m => hr (List.mem_append_left _ m)
  exact (SymState.regsPreserved (st := seek.res.st) (clob := clobber) rfl v _ r hr).trans
    ((kept r h).trans (SymState.regsPreserved (st := beginHeap.res.st)
      (clob := clobber) rfl s _ r hr))

/-- A uniform ordinary-cycle bound. The only multiply is on the tip
path, whose nine-instruction triples block costs twelve cycles. -/
theorem run {image : Image} {startPC : Word}
    (at_code : CodeAt image startPC code) (hp : s.pc = startPC) :
    ∃ t k c, Steps image s k c t ∧ k ≤ c ∧ c ≤ 60915 ∧ Exit startPC s t := by
  obtain ⟨t,k,c,steps,kc,cc,out⟩ := init (s := s.setPC 0x1000#64) rfl
  have rel := Steps.relocate at_code (by decide) steps
  have beginEq : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (startPC - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (startPC - 0x1000#64)) = s
    rw [BitVec.add_comm,BitVec.sub_add_cancel,← hp]
    cases s; rfl
  rw [beginEq] at rel
  exact ⟨_,_,_,rel,kc,cc,(congrArg (· + (startPC - 0x1000#64)) out.pc).trans
    (bv_reloc_pc0 startPC 512),out.root,out.start,out.batch,out.cursor,out.saved,
    out.radix,out.last,out.kept,out.heap.outside,out.heap.fieldAt⟩

theorem keygen (hp : s.pc = 0x117c) :
    ∃ t k c, Steps Keygen.Image2752.image s k c t ∧ k ≤ c ∧ c ≤ 60915 ∧ Exit 0x117c s t :=
  run keygen_at hp

theorem signer (hp : s.pc = 0x583c) :
    ∃ t k c, Steps Signer.image s k c t ∧ k ≤ c ∧ c ≤ 60915 ∧ Exit 0x583c s t :=
  run signer_at hp

#print axioms iteration
#print axioms run
#print axioms keygen
#print axioms signer
end Alias29.U2752.HT3.Frames
