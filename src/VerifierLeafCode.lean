import SymIrAbbrev2752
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

abbrev setup.res : Result :=
  let e0 := (bA (eR .x25) (eC 0xfffffffffffffffd))
  let e1 := (bR (eR .x24) e0)
  let e2 := (bL e1 (eC 40))
  let e3 := (bL (eR .x1) (eC 5))
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := e2, r8 := (eR .x1), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1010), r23 := (eR .x1) }, [(⟨none, 0x1038#64⟩, (.ld (bA (eR .x20) (eC 40)))), (⟨none, 0x1030#64⟩, (.ld (bA (eR .x20) (eC 32)))), (⟨none, 0x1028#64⟩, (.ld (bA (eR .x20) (eC 24)))), (⟨none, 0x1020#64⟩, (.ld (bA (eR .x20) (eC 16)))), (⟨none, 0x1018#64⟩, (.ld (bA (eR .x20) (eC 8)))), (⟨none, 0x1010#64⟩, (.ld (eR .x20))), (⟨none, 0x1008#64⟩, (eR .x27)), (⟨none, 0x1000#64⟩, (bO (bA (bO (bO (bL (.ld (bA e3 (eC 0x30a0))) (eC 33)) (bL (eR .x1) (eC 12))) (bL (eR .x26) (eC 16))) (eC 0x100)) e2))], [.ne (mA .x20 40) ⟨none, 0x1000#64⟩, .ne (mA .x20 40) ⟨none, 0x1008#64⟩, .ne (mA .x20 40) ⟨none, 0x1010#64⟩, .ne (mA .x20 40) ⟨none, 0x1018#64⟩, .ne (mA .x20 40) ⟨none, 0x1020#64⟩, .ne (mA .x20 40) ⟨none, 0x1028#64⟩, .ne (mA .x20 40) ⟨none, 0x1030#64⟩, .valid (mA .x20 40) 8, .ne (mA .x20 32) ⟨none, 0x1000#64⟩, .ne (mA .x20 32) ⟨none, 0x1008#64⟩, .ne (mA .x20 32) ⟨none, 0x1010#64⟩, .ne (mA .x20 32) ⟨none, 0x1018#64⟩, .ne (mA .x20 32) ⟨none, 0x1020#64⟩, .ne (mA .x20 32) ⟨none, 0x1028#64⟩, .valid (mA .x20 32) 8, .ne (mA .x20 24) ⟨none, 0x1000#64⟩, .ne (mA .x20 24) ⟨none, 0x1008#64⟩, .ne (mA .x20 24) ⟨none, 0x1010#64⟩, .ne (mA .x20 24) ⟨none, 0x1018#64⟩, .ne (mA .x20 24) ⟨none, 0x1020#64⟩, .valid (mA .x20 24) 8, .ne (mA .x20 16) ⟨none, 0x1000#64⟩, .ne (mA .x20 16) ⟨none, 0x1008#64⟩, .ne (mA .x20 16) ⟨none, 0x1010#64⟩, .ne (mA .x20 16) ⟨none, 0x1018#64⟩, .valid (mA .x20 16) 8, .ne (mA .x20 8) ⟨none, 0x1000#64⟩, .ne (mA .x20 8) ⟨none, 0x1008#64⟩, .ne (mA .x20 8) ⟨none, 0x1010#64⟩, .valid (mA .x20 8) 8, .ne (mA .x20 0) ⟨none, 0x1000#64⟩, .ne (mA .x20 0) ⟨none, 0x1008#64⟩, .valid (mA .x20 0) 8, .valid ⟨(some e3), 0x30a0#64⟩ 8]⟩, (eC 0x2a9c), .fuel, 34, 34⟩
theorem setup : (symRun { noAlias := true } (LayerDraw.part 649 34) 10772 34) = some setup.res := by rfl
abbrev finish.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eC 131))
  let e3 := (bA (eR .x4) (eC 96))
  let e4 := (.ld e3)
  let e5 := (bL e2 e4)
  let e6 := (bS (eC 0) e4)
  ⟨⟨{ RegFile.init with r6 := e5, r7 := e4, r8 := e6, r20 := (.ld (eR .x12)), r21 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) e6) e6) e5) }, [], [.valid (mA .x4 96) 8, .valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x2b00), .fuel, 11, 14⟩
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
