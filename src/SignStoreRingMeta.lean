import SignStoreBounds
import Alias29StartBase

/-! The 2,752-byte signer's ordinary-ring metadata preparation.
The instructions in the ring prefix are shared with the old ring
(sign_image_2752.py, ring). Check the current executable slice directly. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

def code : List (BitVec 32) :=
  [0x00001537, 0x0e053303, 0x00831313, 0x0e736313, 0x00653023, 0x00053823,
   0x04000593, 0x04050613, 0x00000293, 0x11053303, 0x10853383, 0x44050413,
   0x00000493, 0x00100b93, 0x00bb9b93, 0x001b8b93, 0x01000c37, 0xd38c0c13,
   0x02e00c93, 0x0013fd13, 0x0013d393, 0x00131313, 0x01a30333, 0x00134d93,
   0x017de463, 0x417d8db3, 0x01736463, 0x41730333, 0x00641023, 0x01b41123,
   0x01a40223, 0x009c0db3, 0x000dcd83, 0x01b402a3, 0x00950db3, 0x400dcd83,
   0x01b40323, 0x00148493, 0x00840413, 0xfb94e8e3, 0xff840413, 0xfff48493,
   0x08300193, 0x000b89b7, 0x02098993, 0x000a8a37, 0x00002f37, 0x5c0f0f13]

theorem code_at : CodeAt image 0x69cc code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev part (i n : Nat) := (code.drop i).take n
abbrev pc (i : Nat) : Word := 0x69cc + BitVec.ofNat 64 (4*i)

theorem run (i n : Nat) {r : Result} (hr : symRun {} (part i n) (pc i) n = some r)
    (hi : i+n ≤ code.length) (s : MachineState) (hp : s.pc = pc i) (ok : r.obligs s) :
    Steps image s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub code_at i n hi) s hp ok

abbrev init.res : Result := eval% ((symRun {} (part 0 19) (pc 0) 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem init : (symRun {} (part 0 19) (pc 0) 19) = some init.res := Eq.refl (some init.res)
#print axioms init
abbrev takeBit.res : Result := eval% ((symRun {} (part 19 6) (pc 19) 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem takeBit : (symRun {} (part 19 6) (pc 19) 6) = some takeBit.res := Eq.refl (some takeBit.res)
#print axioms takeBit
abbrev adjustS.res : Result := eval% ((symRun {} (part 25 1) (pc 25) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem adjustS : (symRun {} (part 25 1) (pc 25) 1) = some adjustS.res := Eq.refl (some adjustS.res)
#print axioms adjustS
abbrev cmpO.res : Result := eval% ((symRun {} (part 26 1) (pc 26) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cmpO : (symRun {} (part 26 1) (pc 26) 1) = some cmpO.res := Eq.refl (some cmpO.res)
#print axioms cmpO
abbrev adjustO.res : Result := eval% ((symRun {} (part 27 1) (pc 27) 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem adjustO : (symRun {} (part 27 1) (pc 27) 1) = some adjustO.res := Eq.refl (some adjustO.res)
#print axioms adjustO
abbrev shPair.res : Result := eval% ((symRun {} (part 28 4) (pc 28) 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem shPair : (symRun {} (part 28 4) (pc 28) 4) = some shPair.res := Eq.refl (some shPair.res)
#print axioms shPair
abbrev sbCap.res : Result := eval% ((symRun {} (part 33 2) (pc 33) 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem sbCap : (symRun {} (part 33 2) (pc 33) 2) = some sbCap.res := Eq.refl (some sbCap.res)
#print axioms sbCap
abbrev sbDigit.res : Result := eval% ((symRun {} (part 36 4) (pc 36) 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem sbDigit : (symRun {} (part 36 4) (pc 36) 4) = some sbDigit.res := Eq.refl (some sbDigit.res)
#print axioms sbDigit
abbrev start.res : Result := eval% ((symRun {} (part 40 8) (pc 40) 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem start : (symRun {} (part 40 8) (pc 40) 8) = some start.res := Eq.refl (some start.res)
#print axioms start

def read (s : MachineState) (off : Word) :=
  (s.setReg .x27 ((s.getByte (s.getReg .x27 + off)).zeroExtend 64)).setPC (s.pc+4)

theorem readCap (s : MachineState) (hp : s.pc = pc 32)
    (ho : accessValid (s.getReg .x27 + 0) 1 = true) :
    Steps image s 1 1 (read s 0) :=
  Steps.of_lbu (off := 0) ((CodeAt.fetch_at code_at 32 _ rfl s hp).trans rfl) ho

theorem readDigit (s : MachineState) (hp : s.pc = pc 35)
    (ho : accessValid (s.getReg .x27 + 1024) 1 = true) :
    Steps image s 1 1 (read s 1024) :=
  Steps.of_lbu (off := 1024) ((CodeAt.fetch_at code_at 35 _ rfl s hp).trans rfl) ho

/-- Reuse the bit arithmetic of Alias29RingTurn for the current image.
The comparison branches skip one subtract each. -/
def next (x y : Word) := (x <<< (1 : Nat)) + (y &&& 1)
def reduce (x : Word) := if x.ult 2049#64 then x else x - 2049#64
def draw (s : MachineState) := next (s.getReg .x6) (s.getReg .x7)
def changes := [Reg.x6, .x7, .x26, .x27]

variable {s t : MachineState} {i : Nat}

private theorem sibling (hp : s.pc = pc 19) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps image s j j t ∧ 6 ≤ j ∧ j ≤ 7 ∧ t.pc = pc 26 ∧
      t.getReg .x6 = draw s ∧ t.getReg .x7 = s.getReg .x7 >>> (1 : Nat) ∧
      t.getReg .x26 = s.getReg .x7 &&& 1 ∧ t.getReg .x27 = reduce (draw s ^^^ 1) ∧
      RegsPreserved changes s t ∧ t.mem = s.mem := by
  have h := run 19 6 takeBit (by decide) s hp trivial
  have p : (takeBit.res.toState s).pc =
      if (draw s ^^^ 1).ult (s.getReg .x23) then pc 26 else pc 25 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,6,h,le_rfl,by decide,p,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have g := run 25 1 adjustS (by decide) _ p trivial
    refine ⟨_,7,h.trans g,by decide,le_rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
    · change (draw s ^^^ 1) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      cases r <;> first | rfl | exact absurd (by decide) hr

private theorem own (hp : s.pc = pc 26) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps image s j j t ∧ 1 ≤ j ∧ j ≤ 2 ∧ t.pc = pc 28 ∧
      t.getReg .x6 = reduce (s.getReg .x6) ∧ RegsPreserved [.x6] s t ∧ t.mem = s.mem := by
  have h := run 26 1 cmpO (by decide) s hp trivial
  have p : (cmpO.res.toState s).pc =
      if (s.getReg .x6).ult (s.getReg .x23) then pc 28 else pc 27 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,1,h,le_rfl,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have g := run 27 1 adjustO (by decide) _ p trivial
    refine ⟨_,2,h.trans g,by decide,le_rfl,rfl,?_,?_,rfl⟩
    · change s.getReg .x6 - s.getReg .x23 = _
      rw [w]
    · intro r hr
      cases r <;> first | rfl | exact absurd (by decide) hr

theorem positions (hp : s.pc = pc 19) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps image s j j t ∧ 7 ≤ j ∧ j ≤ 9 ∧ t.pc = pc 28 ∧
      t.getReg .x6 = reduce (draw s) ∧ t.getReg .x7 = s.getReg .x7 >>> (1 : Nat) ∧
      t.getReg .x26 = s.getReg .x7 &&& 1 ∧ t.getReg .x27 = reduce (draw s ^^^ 1) ∧
      RegsPreserved changes s t ∧ t.mem = s.mem := by
  obtain ⟨a,m,r,l,u,p,x,y,b,z,regs,mem⟩ := sibling hp w
  obtain ⟨t,n,q,j,k,e,v,g,f⟩ := own p ((regs _ (by decide)).trans w)
  rw [x] at v
  refine ⟨_,_,r.trans q,by omega,by omega,e,v,(g _ (by decide)).trans y,
    (g _ (by decide)).trans b,(g _ (by decide)).trans z,?_,f.trans mem⟩
  exact regs.trans g (fun _ h => h) (by simp [changes])

end Alias29.U2752.Signer.Scan.Stores.RingMeta
