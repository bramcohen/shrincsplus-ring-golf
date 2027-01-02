import VerifierLayerDraw2752
import VerifierWireFixed2752
import VerificationLeafRun
import HypertreeLeafAnswer
import PairWriteCode

/-! Locate the 34 setup instructions, the common leaf dispatcher
and the answer reduction in the deployed verifier. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x25) (.c 0xfffffffffffffffd#64))
  let e1 : E := (.bin .srl (.reg .x24) e0)
  let e2 : E := (.bin .sll e1 (.c 40#64))
  let e3 : E := (.bin .sll (.reg .x1) (.c 5#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e2, r8 := (.reg .x1), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1010#64), r23 := (.reg .x1) }, [(⟨none, 0x1038#64⟩, (.ld (.bin .add (.reg .x20) (.c 40#64)))), (⟨none, 0x1030#64⟩, (.ld (.bin .add (.reg .x20) (.c 32#64)))), (⟨none, 0x1028#64⟩, (.ld (.bin .add (.reg .x20) (.c 24#64)))), (⟨none, 0x1020#64⟩, (.ld (.bin .add (.reg .x20) (.c 16#64)))), (⟨none, 0x1018#64⟩, (.ld (.bin .add (.reg .x20) (.c 8#64)))), (⟨none, 0x1010#64⟩, (.ld (.reg .x20))), (⟨none, 0x1008#64⟩, (.reg .x27)), (⟨none, 0x1000#64⟩, (.bin .or (.bin .add (.bin .or (.bin .or (.bin .sll (.ld (.bin .add e3 (.c 0x30a0#64))) (.c 33#64)) (.bin .sll (.reg .x1) (.c 12#64))) (.bin .sll (.reg .x26) (.c 16#64))) (.c 0x100#64)) e2))], [.ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1010#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1018#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1020#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1028#64⟩, .ne ⟨(some (.reg .x20)), 40#64⟩ ⟨none, 0x1030#64⟩, .valid ⟨(some (.reg .x20)), 40#64⟩ 8, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1010#64⟩, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1018#64⟩, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1020#64⟩, .ne ⟨(some (.reg .x20)), 32#64⟩ ⟨none, 0x1028#64⟩, .valid ⟨(some (.reg .x20)), 32#64⟩ 8, .ne ⟨(some (.reg .x20)), 24#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 24#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x20)), 24#64⟩ ⟨none, 0x1010#64⟩, .ne ⟨(some (.reg .x20)), 24#64⟩ ⟨none, 0x1018#64⟩, .ne ⟨(some (.reg .x20)), 24#64⟩ ⟨none, 0x1020#64⟩, .valid ⟨(some (.reg .x20)), 24#64⟩ 8, .ne ⟨(some (.reg .x20)), 16#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 16#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x20)), 16#64⟩ ⟨none, 0x1010#64⟩, .ne ⟨(some (.reg .x20)), 16#64⟩ ⟨none, 0x1018#64⟩, .valid ⟨(some (.reg .x20)), 16#64⟩ 8, .ne ⟨(some (.reg .x20)), 8#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 8#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x20)), 8#64⟩ ⟨none, 0x1010#64⟩, .valid ⟨(some (.reg .x20)), 8#64⟩ 8, .ne ⟨(some (.reg .x20)), 0#64⟩ ⟨none, 0x1000#64⟩, .ne ⟨(some (.reg .x20)), 0#64⟩ ⟨none, 0x1008#64⟩, .valid ⟨(some (.reg .x20)), 0#64⟩ 8, .valid ⟨(some e3), 0x30a0#64⟩ 8]⟩, (.c 0x2a9c#64), .fuel, 34, 34⟩
theorem setup : (symRun { noAlias := true } (LayerDraw.part 649 34) 10772 34) = some setup.res := by rfl
abbrev finish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.c 131#64))
  let e3 : E := (.bin .add (.reg .x4) (.c 96#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .sll e2 e4)
  let e6 : E := (.bin .sub (.c 0#64) e4)
  ⟨⟨{ RegFile.init with r6 := e5, r7 := e4, r8 := e6, r20 := (.ld (.reg .x12)), r21 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) e6) e6) e5) }, [], [.valid ⟨(some (.reg .x4)), 96#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x2b00#64), .fuel, 11, 14⟩
theorem finish : (symRun {} (LayerDraw.part 697 11) 10964 11) = some finish.res := by rfl

theorem dispatch : CodeAt image 10908 LeafDispatch.code :=
  LayerDraw.partAt 683 14 (by decide)

theorem prices : setup.res.steps = 34 ∧ setup.res.cycles = 34 ∧
    finish.res.steps = 11 ∧ finish.res.cycles = 14 := by decide +kernel

def first (l : Fin 4) := (Uniform2752.CountScreen.layer l.val).plain + 6

/-- The last absorbing tier has saved three endpoints. Its high mask
is dense through the new count and zero beyond it. -/
structure Entry (s u : MachineState) (l : Fin 4) (xs : Ends) : Prop where
  pc : u.pc = 10772
  pos : u.getReg .x25 = BitVec.ofNat 64 (first l + 3)
  endpointPtr : u.getReg .x20 = src (first l) 0
  bank : PairWrite.Bank u (LayerDraw.tree s l).toNat xs (first l + 3)
  mask : (u.getReg .x24).toNat < 2^(first l + 3)
  layerWord : u.getReg .x1 = BitVec.ofNat 64 l.val
  ptr : u.getReg .x4 = LayerDraw.row l
  leaf : u.getReg .x26 = LayerDraw.leaf s l
  tree : u.getReg .x27 = LayerDraw.tree s l
  bound : (LayerDraw.leaf s l).toNat < 4096
  data : LayerDraw.Rows u

def start (u : MachineState) := setup.res.toState u

theorem Entry.steps {s u : MachineState} {l : Fin 4} {xs : Ends} (e : Entry s u l xs) :
    Steps image u 34 34 (start u) := by
  have ok : setup.res.obligs u := by
    simp only [Result.obligs,setup.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,e.layerWord,e.endpointPtr]
    rcases LayerDraw.cases4 l with rfl|rfl|rfl|rfl <;> decide +kernel
  exact symRun_sound setup (LayerDraw.partAt 649 34 (by decide)) u e.pc ok

#print axioms dispatch
#print axioms prices
#print axioms Entry.steps
end Alias29.U2752.Verifier.Leaf
