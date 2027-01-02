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

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.ld (.c 0x1110#64)), r7 := (.ld (.c 0x1108#64)), r8 := (.c 0x1440#64), r9 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r23 := (.c 0x801#64), r24 := (.c 0xfe8116#64), r25 := (.c 46#64), r30 := (.bin .sll (.ld (.c 0x3120#64)) (.c 32#64)) }, [(⟨none, 0x1010#64⟩, (.c 0#64)), (⟨none, 0x1000#64⟩, (.bin .or (.bin .sll (.ld (.c 0x10e0#64)) (.c 8#64)) (.c 231#64)))], []⟩, (.c 0x19bc#64), .fuel, 23, 23⟩
theorem init : (symRun {} (part 0 23) (pc 0) 23) = some init.res := by rfl
abbrev takeBit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x6) (.c 1#64))
  let e1 : E := (.bin .and (.reg .x7) (.c 1#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .xor e2 (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.bin .srl (.reg .x7) (.c 1#64)), r26 := e1, r27 := e3 }, [], []⟩, (.ite .ltu e3 (.reg .x23) (.c 0x19d8#64) (.c 0x19d4#64)), .branch, 6, 6⟩
theorem takeBit : (symRun {} (part 23 6) (pc 23) 6) = some takeBit.res := by rfl
abbrev adjustS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .sub (.reg .x27) (.reg .x23)) }, [], []⟩, (.c 0x19d8#64), .fuel, 1, 1⟩
theorem adjustS : (symRun {} (part 29 1) (pc 29) 1) = some adjustS.res := by rfl
abbrev cmpO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x6) (.reg .x23) (.c 0x19e0#64) (.c 0x19dc#64)), .branch, 1, 1⟩
theorem cmpO : (symRun {} (part 30 1) (pc 30) 1) = some cmpO.res := by rfl
abbrev adjustO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.reg .x6) (.reg .x23)) }, [], []⟩, (.c 0x19e0#64), .fuel, 1, 1⟩
theorem adjustO : (symRun {} (part 31 1) (pc 31) 1) = some adjustO.res := by rfl
abbrev shPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x24) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 4) (.bin (.st .h 2) (.bin (.st .h 0) (.ld (.reg .x8)) (.reg .x6)) (.reg .x27)) (.reg .x26)))], [.valid ⟨(some (.reg .x8)), 4#64⟩ 1, .valid ⟨(some (.reg .x8)), 2#64⟩ 2, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 2]⟩, (.c 0x19f0#64), .fuel, 4, 4⟩
theorem shPair : (symRun {} (part 32 4) (pc 32) 4) = some shPair.res := by rfl
abbrev sbCap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x10) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 5) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 5#64⟩ 1]⟩, (.c 0x19fc#64), .fuel, 2, 2⟩
theorem sbCap : (symRun {} (part 37 2) (pc 37) 2) = some sbCap.res := by rfl
abbrev sbDigit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 8#64)), r9 := e0 }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 6) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 6#64⟩ 1]⟩, (.ite .ltu e0 (.reg .x25) (.c 0x19bc#64) (.c 0x1a10#64)), .branch, 4, 4⟩
theorem sbDigit : (symRun {} (part 40 4) (pc 40) 4) = some sbDigit.res := by rfl
abbrev rewind.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.c 0x428#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .bu 6) e1)
  let e3 : E := (.bin .add e2 (.c 13#64))
  let e4 : E := (.bin .sll e3 (.c 8#64))
  let e5 : E := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64))
  let e6 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  let e7 : E := (.bin .sll e6 (.c 26#64))
  let e8 : E := (.ld e5)
  let e9 : E := (.un (.ld .hu 0) e8)
  let e10 : E := (.bin .sll e9 (.c 14#64))
  let e11 : E := (.bin .add e7 e10)
  let e12 : E := (.bin .add e11 (.c 0x100#64))
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r6 := e4, r7 := (.c 0x2200#64), r8 := e5, r9 := e6, r13 := (.ld (.c 0x2000#64)), r14 := (.ld (.c 0x2008#64)), r15 := (.ld (.c 0x2010#64)), r19 := (.c 0x25c0#64), r24 := (.bin .add e11 (.c 0x2300#64)), r28 := (.bin .add e12 e4), r29 := e12 }, [], [.align8 (.reg .x10), .valid ⟨(some (.reg .x10)), 0x42e#64⟩ 1, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0xfffffffffffffff8#64⟩ 2]⟩, (.c 0x1b10#64), .jump, 21, 21⟩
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
