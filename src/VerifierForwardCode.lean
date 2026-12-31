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

abbrev init.res : Result := eval% ((symRun {} (part 0 23) (pc 0) 23).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem init : (symRun {} (part 0 23) (pc 0) 23) = some init.res := Eq.refl (some init.res)
#print axioms init
abbrev takeBit.res : Result := eval% ((symRun {} (part 23 6) (pc 23) 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem takeBit : (symRun {} (part 23 6) (pc 23) 6) = some takeBit.res := Eq.refl (some takeBit.res)
#print axioms takeBit
abbrev adjustS.res : Result := eval% ((symRun {} (part 29 1) (pc 29) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem adjustS : (symRun {} (part 29 1) (pc 29) 1) = some adjustS.res := Eq.refl (some adjustS.res)
#print axioms adjustS
abbrev cmpO.res : Result := eval% ((symRun {} (part 30 1) (pc 30) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cmpO : (symRun {} (part 30 1) (pc 30) 1) = some cmpO.res := Eq.refl (some cmpO.res)
#print axioms cmpO
abbrev adjustO.res : Result := eval% ((symRun {} (part 31 1) (pc 31) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem adjustO : (symRun {} (part 31 1) (pc 31) 1) = some adjustO.res := Eq.refl (some adjustO.res)
#print axioms adjustO
abbrev shPair.res : Result := eval% ((symRun {} (part 32 4) (pc 32) 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem shPair : (symRun {} (part 32 4) (pc 32) 4) = some shPair.res := Eq.refl (some shPair.res)
#print axioms shPair
abbrev sbCap.res : Result := eval% ((symRun {} (part 37 2) (pc 37) 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem sbCap : (symRun {} (part 37 2) (pc 37) 2) = some sbCap.res := Eq.refl (some sbCap.res)
#print axioms sbCap
abbrev sbDigit.res : Result := eval% ((symRun {} (part 40 4) (pc 40) 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem sbDigit : (symRun {} (part 40 4) (pc 40) 4) = some sbDigit.res := Eq.refl (some sbDigit.res)
#print axioms sbDigit
abbrev rewind.res : Result := eval% ((symRun {} (part 44 21) (pc 44) 21).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rewind : (symRun {} (part 44 21) (pc 44) 21) = some rewind.res := Eq.refl (some rewind.res)
#print axioms rewind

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
