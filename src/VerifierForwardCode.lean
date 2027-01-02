import SymIrAbbrev2752
import VerifierPathDivide

/-! The 2,752-byte verifier from the first ring instruction through the
jump to the guard. The forward loop has the same layout as the signer
in SignStoreRingMeta, with a different cap table and a live nonce. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000

def part (i n : Nat) := (ring.drop i).take n
def pc (i : Nat) : Word := 6496 + BitVec.ofNat 64 (4*i)

private theorem size : ring.length = 231 := by
  have h := lengths
  simp only [List.map_cons, List.cons.injEq] at h
  exact h.2.2.2.2.1

theorem atPart (i n : Nat) (hi : i+n ≤ 231) : CodeAt image (pc i) (part i n) :=
  CodeAt.sub PathDivide.ring_at i n (by rw [size]; exact hi)

theorem run (i n : Nat) {r : Result} (hr : symRun {} (part i n) (pc i) n = some r)
    (hi : i+n ≤ 231) (s : MachineState) (hp : s.pc = pc i) (ok : r.obligs s) :
    Steps image s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (atPart i n hi) s hp ok

abbrev init.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := (.ld (eC 0x1110)), r7 := (.ld (eC 0x1108)), r8 := (eC 0x1440), r9 := (eC 0), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040), r23 := (eC 0x801), r24 := (eC 0xfe8116), r25 := (eC 46), r30 := (bL (.ld (eC 0x3120)) (eC 32)) }, [(⟨none, 0x1010#64⟩, (eC 0)), (⟨none, 0x1000#64⟩, (bO (bL (.ld (eC 0x10e0)) (eC 8)) (eC 231)))], []⟩, (eC 0x19bc), .fuel, 23, 23⟩
theorem init : (symRun {} (part 0 23) (pc 0) 23) = some init.res := by rfl
abbrev takeBit.res : Result :=
  let e0 := (bL (eR .x6) (eC 1))
  let e1 := (bN (eR .x7) (eC 1))
  let e2 := (bA e0 e1)
  let e3 := (bX e2 (eC 1))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (bR (eR .x7) (eC 1)), r26 := e1, r27 := e3 }, [], []⟩, (.ite .ltu e3 (eR .x23) (eC 0x19d8) (eC 0x19d4)), .branch, 6, 6⟩
theorem takeBit : (symRun {} (part 23 6) (pc 23) 6) = some takeBit.res := by rfl
abbrev adjustS.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bS (eR .x27) (eR .x23)) }, [], []⟩, (eC 0x19d8), .fuel, 1, 1⟩
theorem adjustS : (symRun {} (part 29 1) (pc 29) 1) = some adjustS.res := by rfl
abbrev cmpO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x6) (.reg .x23) (.c 0x19e0#64) (.c 0x19dc#64)), .branch, 1, 1⟩
theorem cmpO : (symRun {} (part 30 1) (pc 30) 1) = some cmpO.res := by rfl
abbrev adjustO.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (bS (eR .x6) (eR .x23)) }, [], []⟩, (eC 0x19e0), .fuel, 1, 1⟩
theorem adjustO : (symRun {} (part 31 1) (pc 31) 1) = some adjustO.res := by rfl
abbrev shPair.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bA (eR .x24) (eR .x9)) }, [((mA .x8 0), (.bin (.st .b 4) (.bin (.st .h 2) (.bin (.st .h 0) (.ld (eR .x8)) (eR .x6)) (eR .x27)) (eR .x26)))], [.valid (mA .x8 4) 1, .valid (mA .x8 2) 2, .align8 (eR .x8), .valid (mA .x8 0) 2]⟩, (eC 0x19f0), .fuel, 4, 4⟩
theorem shPair : (symRun {} (part 32 4) (pc 32) 4) = some shPair.res := by rfl
abbrev sbCap.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bA (eR .x10) (eR .x9)) }, [((mA .x8 0), (.bin (.st .b 5) (.ld (eR .x8)) (eR .x27)))], [.align8 (eR .x8), .valid (mA .x8 5) 1]⟩, (eC 0x19fc), .fuel, 2, 2⟩
theorem sbCap : (symRun {} (part 37 2) (pc 37) 2) = some sbCap.res := by rfl
abbrev sbDigit.res : Result :=
  let e0 := (bA (eR .x9) (eC 1))
  ⟨⟨{ RegFile.init with r8 := (bA (eR .x8) (eC 8)), r9 := e0 }, [((mA .x8 0), (.bin (.st .b 6) (.ld (eR .x8)) (eR .x27)))], [.align8 (eR .x8), .valid (mA .x8 6) 1]⟩, (.ite .ltu e0 (eR .x25) (eC 0x19bc) (eC 0x1a10)), .branch, 4, 4⟩
theorem sbDigit : (symRun {} (part 40 4) (pc 40) 4) = some sbDigit.res := by rfl
abbrev rewind.res : Result :=
  let e0 := (bA (eR .x10) (eC 0x428))
  let e1 := (.ld e0)
  let e2 := (.un (.ld .bu 6) e1)
  let e3 := (bA e2 (eC 13))
  let e4 := (bL e3 (eC 8))
  let e5 := (bA (eR .x8) (eC 0xfffffffffffffff8))
  let e6 := (bA (eR .x9) (eC 0xffffffffffffffff))
  let e7 := (bL e6 (eC 26))
  let e8 := (.ld e5)
  let e9 := (.un (.ld .hu 0) e8)
  let e10 := (bL e9 (eC 14))
  let e11 := (bA e7 e10)
  let e12 := (bA e11 (eC 0x100))
  ⟨⟨{ RegFile.init with r3 := (eC 131), r6 := e4, r7 := (eC 0x2200), r8 := e5, r9 := e6, r13 := (.ld (eC 0x2000)), r14 := (.ld (eC 0x2008)), r15 := (.ld (eC 0x2010)), r19 := (eC 0x25c0), r24 := (bA e11 (eC 0x2300)), r28 := (bA e12 e4), r29 := e12 }, [], [.align8 (eR .x10), .valid (mA .x10 0x42e) 1, .align8 (eR .x8), .valid (mA .x8 0xfffffffffffffff8) 2]⟩, (eC 0x1b10), .jump, 21, 21⟩
theorem rewind : (symRun {} (part 44 21) (pc 44) 21) = some rewind.res := by rfl

def read (s : MachineState) (off : Word) :=
  (s.setReg .x27 ((s.getByte (s.getReg .x27 + off)).zeroExtend 64)).setPC (s.pc+4)

theorem readCap (s : MachineState) (hp : s.pc = pc 36)
    (ho : accessValid (s.getReg .x27 + 0) 1 = true) :
    Steps image s 1 1 (read s 0) :=
  Steps.of_lbu (off := 0) (((atPart 36 1 (by decide)).fetch _ hp).trans rfl) ho

theorem readDigit (s : MachineState) (hp : s.pc = pc 39)
    (ho : accessValid (s.getReg .x27 + 1024) 1 = true) :
    Steps image s 1 1 (read s 1024) :=
  Steps.of_lbu (off := 1024) (((atPart 39 1 (by decide)).fetch _ hp).trans rfl) ho

#print axioms atPart
#print axioms run
#print axioms readCap
#print axioms readDigit
end Alias29.U2752.Verifier.Forward
