import SignLowerRead

/-! The tree prologue calls the leaf builder. From its return PC the
signer installs ports and frames and descends to heap index two. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Signer.Scan.Attached (callPC treePC resultPC call)

variable {s t u : MachineState} {l : Layer}

def leafPC (l : Layer) : Word := choose l 0x3e08 0x491c 0x5420
def resumePC (l : Layer) : Word := choose l 0x3758 0x41fc 0x4d28
def offers (l : Layer) : Word := choose l 898520 1090041 1328199

private def entryCode (l : Layer) : List (BitVec 32) :=
  [0x000b21b7,0x0011b023,0x00b1b423,choose l 0x6b4000ef 0x724000ef 0x6fc000ef]

private theorem entry_at (l : Layer) : CodeAt image (treePC l) (entryCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev enter0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x3758#64), r3 := (.c 0xb2000#64) }, [(⟨none, 0xb2008#64⟩, (.reg .x11)), (⟨none, 0xb2000#64⟩, (.reg .x1))], []⟩, (.c 0x3e08#64), .jump, 4, 4⟩
theorem enter0 : (symRun {} (entryCode .ht0) (treePC .ht0) 4) = some enter0.res := by rfl

def enter (l : Layer) : Result :=
  { enter0.res with
    st := { enter0.res.st with regs := { enter0.res.st.regs with r1 := .c (resumePC l) } }
    pc := .c (leafPC l) }

private theorem enter_exec (l : Layer) :
    symRun {} (entryCode l) (treePC l) 4 = some (enter l) := by cases l <;> rfl

/-- The link and tree index survive in two adjacent control words. -/
structure Leaf (l : Layer) (link : Word) (s t : MachineState) : Prop where
  pc : t.pc = leafPC l
  ret : t.getReg .x1 = resumePC l
  control : t.getReg .x3 = 0xb2000
  saved : t.getMem 0xb2000 = link
  index : t.getMem 0xb2008 = s.getReg .x11
  mem : ∀ a, a ≠ 0xb2000 → a ≠ 0xb2008 → t.getMem a = s.getMem a
  kept : RegsPreserved [.x1,.x3] s t

theorem entry (hp : s.pc = treePC l) :
    ∃ t, Steps image s 4 4 t ∧ Leaf l (s.getReg .x1) s t := by
  have mem (a : Word) : ((enter l).toState s).getMem a =
      if a = 0xb2008 then s.getReg .x11 else if a = 0xb2000 then s.getReg .x1 else s.getMem a := rfl
  refine ⟨_,symRun_sound (enter_exec l) (entry_at l) s hp True.intro,rfl,rfl,rfl,?_,?_,?_,
    SymState.regsPreserved (st := (enter l).st) rfl s _⟩
  · rw [mem,if_neg (by decide),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h2,if_neg h1]

theorem to_leaves (hp : s.pc = callPC l) :
    ∃ t, Steps image s 5 5 t ∧ Leaf l (resultPC l) s t := by
  let v := (s.setReg .x1 (resultPC l)).setPC (treePC l)
  obtain ⟨t,steps,out⟩ := entry (l := l) (s := v) rfl
  refine ⟨t,(call hp).trans steps,out.pc,out.ret,out.control,out.saved,out.index,out.mem,?_⟩
  intro r hr
  rw [out.kept r hr]
  cases r <;> first | rfl | exact absurd hr (by decide)

private def portCode (l : Layer) : List (BitVec 32) :=
  [0x000b21b7,choose l 0x000db437 0x0010a437 0x00144437,choose l 0x5d840413 0x1f940413 0x44740413,
   0x0081a823,0x00000293,0x00002537,0x04000593,0x04050613,0x0081b403,0x00853423]

private theorem port_at (l : Layer) : CodeAt image (resumePC l) (portCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev ports0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xb2008#64))
  ⟨⟨{ RegFile.init with r3 := (.c 0xb2000#64), r5 := (.c 0#64), r8 := e0, r10 := (.c 0x2000#64), r11 := (.c 64#64), r12 := (.c 0x2040#64) }, [(⟨none, 0x2008#64⟩, e0), (⟨none, 0xb2010#64⟩, (.bin (.st .w 0) (.ld (.c 0xb2010#64)) (.c 0xdb5d8#64)))], []⟩, (.c 0x3780#64), .fuel, 10, 10⟩
theorem ports0 : (symRun {} (portCode .ht0) (resumePC .ht0) 10) = some ports0.res := by rfl
abbrev ports1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xb2008#64))
  ⟨⟨{ RegFile.init with r3 := (.c 0xb2000#64), r5 := (.c 0#64), r8 := e0, r10 := (.c 0x2000#64), r11 := (.c 64#64), r12 := (.c 0x2040#64) }, [(⟨none, 0x2008#64⟩, e0), (⟨none, 0xb2010#64⟩, (.bin (.st .w 0) (.ld (.c 0xb2010#64)) (.c 0x10a1f9#64)))], []⟩, (.c 0x4224#64), .fuel, 10, 10⟩
theorem ports1 : (symRun {} (portCode .ht1) (resumePC .ht1) 10) = some ports1.res := by rfl
abbrev ports2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xb2008#64))
  ⟨⟨{ RegFile.init with r3 := (.c 0xb2000#64), r5 := (.c 0#64), r8 := e0, r10 := (.c 0x2000#64), r11 := (.c 64#64), r12 := (.c 0x2040#64) }, [(⟨none, 0x2008#64⟩, e0), (⟨none, 0xb2010#64⟩, (.bin (.st .w 0) (.ld (.c 0xb2010#64)) (.c 0x144447#64)))], []⟩, (.c 0x4d50#64), .fuel, 10, 10⟩
theorem ports2 : (symRun {} (portCode .ht2) (resumePC .ht2) 10) = some ports2.res := by rfl

def ports (l : Layer) := choose l ports0.res ports1.res ports2.res

private theorem ports_exec (l : Layer) :
    symRun {} (portCode l) (resumePC l) 10 = some (ports l) := by
  cases l
  · exact ports2
  · exact ports1
  · exact ports0

structure Ports (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = start l
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (offers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 → t.getMem a = s.getMem a
  kept : RegsPreserved [.x3,.x5,.x8,.x10,.x11,.x12] s t

theorem ports_run (hp : s.pc = resumePC l) : ∃ t, Steps image s 10 10 t ∧ Ports l s t := by
  have ok : (ports l).obligs s := by cases l <;> trivial
  have run : Steps image s 10 10 ((ports l).toState s) := by
    have h := symRun_sound (ports_exec l) (port_at l) s hp ok
    cases l <;> exact h
  have mem (a : Word) : ((ports l).toState s).getMem a =
      if a = 0x2008 then s.getMem 0xb2008 else if a = 0xb2010 then
        low (s.getMem 0xb2010) (offers l) else s.getMem a := by cases l <;> rfl
  refine ⟨_,run,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,
    by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_,
    SymState.regsPreserved (st := (ports l).st) (by cases l <;> rfl) s _⟩
  · rw [mem,if_pos rfl]
  · rw [mem,if_neg (by decide),if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h1,if_neg h2]

/-- The initialized words and registers which survive the read-only
part of seek. The control link and tree index stay at 0xb2000/8. -/
structure Ready (l : Layer) (s t : MachineState) : Prop where
  state : t.getReg .x2 = s.getReg .x2
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  root : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  saved : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = addr (length l)
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (offers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 →
    (a.toNat < base 1 ∨ base (length l+1) ≤ a.toNat) → t.getMem a = s.getMem a
  heap : ∃ p, Ports l s p ∧ Heap l (length l) p t

theorem Ready.keep (ready : Ready l s t) (keep : TopSeek.Kept t u) : Ready l s u := by
  obtain ⟨p,ports,heap⟩ := ready.heap
  refine ⟨(keep.regs _ (by decide)).trans ready.state,
    (keep.regs _ (by decide)).trans ready.control,(keep.regs _ (by decide)).trans ready.mode,
    (keep.regs _ (by decide)).trans ready.root,(keep.regs _ (by decide)).trans ready.batch,
    (keep.regs _ (by decide)).trans ready.packet,(keep.regs _ (by decide)).trans ready.size,
    (keep.regs _ (by decide)).trans ready.output,(keep.regs _ (by decide)).trans ready.saved,
    (keep.regs _ (by decide)).trans ready.radix,(keep.regs _ (by decide)).trans ready.last,
    (congrFun keep.mem _).trans ready.index,(congrFun keep.mem _).trans ready.count,
    ?_,p,ports,heap.congr keep.mem⟩
  intro a h1 h2 ha
  exact (congrFun keep.mem _).trans (ready.mem a h1 h2 ha)

theorem prepare (port : Ports l s t) (exit : Exit l t u) : Ready l s u := by
  refine ⟨(exit.kept _ (by decide)).trans (port.kept _ (by decide)),
    (exit.kept _ (by decide)).trans port.control,(exit.kept _ (by decide)).trans port.mode,
    exit.start,exit.batch,(exit.kept _ (by decide)).trans port.packet,
    (exit.kept _ (by decide)).trans port.size,(exit.kept _ (by decide)).trans port.output,
    exit.saved,exit.radix,exit.last,?_,?_,?_,t,port,exit.heap⟩
  · exact (exit.heap.outside _ (.inl (by decide))).trans port.index
  · exact (exit.heap.outside _ (.inr (by cases l <;> decide))).trans port.count
  · intro a h1 h2 ha
    exact (exit.heap.outside a ha).trans (port.mem a h1 h2)

theorem Ready.read (ready : Ready l s t) (j : Nat) (lo : 1 ≤ j) (hi : j < LowerFrames.count l) :
    Fields l j t := by
  obtain ⟨_,_,heap⟩ := ready.heap
  exact heap.readback j lo hi

/-- The entry state here is the return from the leaf routine. -/
theorem startup (hp : s.pc = resumePC l) :
    ∃ t k c, Steps image s k c t ∧ k ≤ c ∧ c ≤ 36 + 74 * length l ∧
      t.pc = seekPC l ∧ t.getReg .x4 = addr 2 ∧ Ready l s t := by
  obtain ⟨p,init,port⟩ := ports_run hp
  obtain ⟨r,k,c,build,kc,cc,exit⟩ := run port.pc
  obtain ⟨t,step,pc,ptr,keep,_⟩ := exit.descend
  exact ⟨_,_,_,init.trans (build.trans step),by omega,by omega,pc,ptr,(prepare port exit).keep keep⟩

#print axioms to_leaves
#print axioms startup
end Alias29.U2752.LowerFrames
