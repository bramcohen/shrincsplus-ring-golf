import SignLogHeadLoop2752

/-! See docs/reduction/SignLogHeadClear2752.md. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def field (s : MachineState) (p off : Word) : Word :=
  (extractWord32 (s.getMem (p+off)) 0).zeroExtend 64

structure Layout (s : MachineState) (p q : Word) : Prop where
  root : (s.getReg .x6).toNat % 8 = 0
  child : accessValid (s.getReg .x6 + 16) 4 = true
  aligned : (field s (s.getReg .x6) 16).toNat % 8 = 0
  first : accessValid (field s (s.getReg .x6) 16 + 8) 4 = true
  second : accessValid (field s (s.getReg .x6) 16 + 72) 4 = true
  left : field s (field s (s.getReg .x6) 16) 8 = p
  right : field s (field s (s.getReg .x6) 16) 72 = q
  leftValid : Valid p
  rightValid : Valid q

private def start : Result := (symRun {} (code.take 5) 0x3be8 5).get (by decide +kernel)

private theorem start_ok : symRun {} (code.take 5) 0x3be8 5 = some start :=
  (Option.some_get _).symm

variable {s t : MachineState} {im : Image} {p q : Word}

theorem enter (atCode : CodeAt im 0x3be8 code) (pc : s.pc = 0x3be8) (data : Layout s p q) :
    ∃ t, Steps im s 5 5 t ∧ At p q 0 t ∧ RegsPreserved changed s t ∧
      t.getReg .x26 = 0 ∧ t.mem = s.mem := by
  have ok : start.obligs s := by
    exact ⟨data.second,data.aligned,data.first,data.root,data.child⟩
  have run : Steps im s 5 5 (start.toState s) :=
    symRun_sound start_ok (CodeAt.sub atCode 0 5 (by decide)) s pc ok
  refine ⟨_,run,⟨rfl,?_,?_,rfl⟩,SymState.regsPreserved (st := start.st) rfl s _,rfl,rfl⟩
  · exact data.left.trans (BitVec.add_zero p).symm
  · exact data.right.trans (BitVec.add_zero q).symm

theorem clear (atCode : CodeAt im 0x3be8 code) (pc : s.pc = 0x3be8) (data : Layout s p q) :
    ∃ t, Steps im s 390 390 t ∧ Cleared p q 64 s t ∧ RegsPreserved changed s t ∧
      t.getReg .x26 = 0 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x9 = slot p 64 ∧ t.getReg .x8 = slot q 64 ∧ t.getReg .x13 = 0 := by
  obtain ⟨a,head,init,first,flag,mem⟩ := enter atCode pc data
  obtain ⟨u,steps,last,out,keep,zero⟩ := loop atCode data.leftValid data.rightValid init
    (Nat.le_refl 64)
  have back := Steps.of_ret atCode 11 rfl u (show u.pc = 0x3c14 from last.pc)
  have regs : RegsPreserved changed s u := fun r hr => (keep r hr).trans (first r hr)
  refine ⟨_,(head.trans steps).trans back,⟨out.zero,?_⟩,
    fun r hr => MachineState.getReg_setPC.trans (regs r hr),
    MachineState.getReg_setPC.trans (zero.trans flag),?_,
    MachineState.getReg_setPC.trans last.left,MachineState.getReg_setPC.trans last.right,
    MachineState.getReg_setPC.trans last.counter⟩
  · intro x hx
    exact (out.other x hx).trans (congrFun mem x)
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by unfold changed; decide)]

end Alias29.U2752.LogHeads
