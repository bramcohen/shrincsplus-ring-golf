import HT3FinalFrame2752

/-! The static words needed by the two children of the root. Read
them directly from the 823-frame installer, including the two initially
empty output lists and all four grandchild array addresses. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read)
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {s t u v : MachineState} {b ra : Word} {im : Image}

def fixed : List Nat :=
  [0x9204c,0x92050,0x92080,0x92088,0x92090,0x92094,0x920b0,0x920b4,0x920b8,
   0x920c0,0x920d0,0x920d4,0x920f0,0x920f8,0x92130,0x92170,0x921b0,0x921f0]

structure Headers (s : MachineState) : Prop where
  modulus : read s 0x9204c = 524288
  root : read s 0x92050 = 0x92080
  start2 : read s 0x92080 = 0xc0000
  limit2 : read s 0x92088 = 0xf81e0
  kids2 : read s 0x92090 = 0x92100
  parent2 : read s 0x92094 = 0x92040
  out2 : read s 0x920b0 = 0x1303c0
  empty2 : read s 0x920b4 = 0x1303c0
  stop2 : read s 0x920b8 = 0x1373fc
  start3 : read s 0x920c0 = 0x13e438
  kids3 : read s 0x920d0 = 0x92180
  parent3 : read s 0x920d4 = 0x92040
  out3 : read s 0x920f0 = 0x1ae7f8
  stop3 : read s 0x920f8 = 0x1b5834
  out4 : read s 0x92130 = 0x1d3d70
  out5 : read s 0x92170 = 0x1ee110
  out6 : read s 0x921b0 = 0x2084b0
  out7 : read s 0x921f0 = 0x222850

theorem headers (heap : Frames.Heap 823 s t) :
    Headers t ∧ read t 0x920f4 = 0x1ae7f8 := by
  have f1 := heap.readback 1 (by decide) (by decide)
  have f2 := heap.readback 2 (by decide) (by decide)
  have f3 := heap.readback 3 (by decide) (by decide)
  have f4 := heap.readback 4 (by decide) (by decide)
  have f5 := heap.readback 5 (by decide) (by decide)
  have f6 := heap.readback 6 (by decide) (by decide)
  have f7 := heap.readback 7 (by decide) (by decide)
  exact ⟨⟨congrArg BitVec.toNat f1.modulus,congrArg BitVec.toNat f1.left,
    congrArg BitVec.toNat f2.start,congrArg BitVec.toNat f2.limit,
    congrArg BitVec.toNat f2.left,congrArg BitVec.toNat f2.parent,
    congrArg BitVec.toNat f2.out,congrArg BitVec.toNat f2.used,congrArg BitVec.toNat f2.stop,
    congrArg BitVec.toNat f3.start,congrArg BitVec.toNat f3.left,congrArg BitVec.toNat f3.parent,
    congrArg BitVec.toNat f3.out,congrArg BitVec.toNat f3.stop,
    congrArg BitVec.toNat f4.out,congrArg BitVec.toNat f5.out,
    congrArg BitVec.toNat f6.out,congrArg BitVec.toNat f7.out⟩,congrArg BitVec.toNat f3.used⟩

theorem Headers.move (a : Headers s) (keep : ∀ z ∈ fixed, read t z = read s z) : Headers t := by
  cases a
  constructor <;> rw [keep _ (by decide)] <;> assumption

structure Control (s : MachineState) (ra : Word) : Prop where
  root : s.getReg .x6 = 0x92040
  link : TopCall.Saved s ra
  ports : TopHash.Ports s

def stable : List Reg := [.x3,.x5,.x6,.x10,.x11,.x12,.x27]

theorem Control.move (a : Control s ra) (regs : ∀ r ∈ stable, t.getReg r = s.getReg r)
    (link : t.getMem 0xb2000 = s.getMem 0xb2000) : Control t ra :=
  ⟨(regs _ (by decide)).trans a.root,
    ⟨(regs _ (by decide)).trans a.link.ctrl,link.trans a.link.link⟩,
    ⟨(regs _ (by decide)).trans a.ports.mode,(regs _ (by decide)).trans a.ports.src,
      (regs _ (by decide)).trans a.ports.bytes,(regs _ (by decide)).trans a.ports.dst,
      (regs _ (by decide)).trans a.ports.radix⟩⟩

structure Initial (s : MachineState) (ra : Word) : Prop where
  control : Control s ra
  staticWords : Headers s
  empty3 : read s 0x920f4 = 0x1ae7f8

/-- These are the memory and register equalities needed from the
intervening traversal before it starts combining frame 3. -/
structure Preserved (s t : MachineState) : Prop where
  regs : ∀ r ∈ stable, t.getReg r = s.getReg r
  link : t.getMem 0xb2000 = s.getMem 0xb2000
  fields : ∀ z ∈ 0x920f4 :: fixed, read t z = read s z

theorem Initial.move (a : Initial s ra) (h : Preserved s t) : Initial t ra :=
  ⟨a.control.move h.regs h.link,
    a.staticWords.move (fun z hmem => h.fields z (List.mem_cons_of_mem _ hmem)),
    (h.fields _ List.mem_cons_self).trans a.empty3⟩

theorem initial {base : Word} (ports : TopCall.Ports b s t) (link : s.getMem 0xb2000 = ra)
    (exit : Frames.Exit base t u) : Initial u ra := by
  have saved := ports.saved link
  obtain ⟨h,empty⟩ := headers exit.heap
  exact ⟨⟨exit.start,⟨(exit.kept _ (by decide)).trans saved.ctrl,
      (exit.heap.outside _ (by unfold Frames.base; decide)).trans saved.link⟩,
    ⟨(exit.kept _ (by decide)).trans ports.mode,(exit.kept _ (by decide)).trans ports.src,
      (exit.kept _ (by decide)).trans ports.size,(exit.kept _ (by decide)).trans ports.dst,
      exit.radix⟩⟩,h,empty⟩

theorem install (code : TopCall.Code im b) (frames : CodeAt im (b+0x34) Frames.code)
    (pc : s.pc = b+0x10) (link : s.getMem 0xb2000 = ra) :
    ∃ t u k c, Steps im s 9 9 t ∧ TopCall.Ports b s t ∧
      Steps im t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧ Frames.Exit (b+0x34) t u ∧ Initial u ra := by
  obtain ⟨t,run,ports⟩ := code.ports pc
  obtain ⟨u,k,c,init,le,bound,out⟩ := Frames.run frames ports.pc
  exact ⟨t,u,k,c,run,ports,init,le,bound,out,initial ports link out⟩

#print axioms headers
#print axioms Initial.move
#print axioms install
end Alias29.U2752.HT3.Before
