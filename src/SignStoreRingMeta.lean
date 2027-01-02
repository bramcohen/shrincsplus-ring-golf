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

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.ld (.c 0x1110#64)), r7 := (.ld (.c 0x1108#64)), r8 := (.c 0x1440#64), r9 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r23 := (.c 0x801#64), r24 := (.c 0xfffd38#64), r25 := (.c 46#64) }, [(⟨none, 0x1010#64⟩, (.c 0#64)), (⟨none, 0x1000#64⟩, (.bin .or (.bin .sll (.ld (.c 0x10e0#64)) (.c 8#64)) (.c 231#64)))], []⟩, (.c 0x6a18#64), .fuel, 19, 19⟩
theorem init : (symRun {} (part 0 19) (pc 0) 19) = some init.res := by rfl
abbrev takeBit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x6) (.c 1#64))
  let e1 : E := (.bin .and (.reg .x7) (.c 1#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .xor e2 (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.bin .srl (.reg .x7) (.c 1#64)), r26 := e1, r27 := e3 }, [], []⟩, (.ite .ltu e3 (.reg .x23) (.c 0x6a34#64) (.c 0x6a30#64)), .branch, 6, 6⟩
theorem takeBit : (symRun {} (part 19 6) (pc 19) 6) = some takeBit.res := by rfl
abbrev adjustS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .sub (.reg .x27) (.reg .x23)) }, [], []⟩, (.c 0x6a34#64), .fuel, 1, 1⟩
theorem adjustS : (symRun {} (part 25 1) (pc 25) 1) = some adjustS.res := by rfl
abbrev cmpO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x6) (.reg .x23) (.c 0x6a3c#64) (.c 0x6a38#64)), .branch, 1, 1⟩
theorem cmpO : (symRun {} (part 26 1) (pc 26) 1) = some cmpO.res := by rfl
abbrev adjustO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.reg .x6) (.reg .x23)) }, [], []⟩, (.c 0x6a3c#64), .fuel, 1, 1⟩
theorem adjustO : (symRun {} (part 27 1) (pc 27) 1) = some adjustO.res := by rfl
abbrev shPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x24) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 4) (.bin (.st .h 2) (.bin (.st .h 0) (.ld (.reg .x8)) (.reg .x6)) (.reg .x27)) (.reg .x26)))], [.valid ⟨(some (.reg .x8)), 4#64⟩ 1, .valid ⟨(some (.reg .x8)), 2#64⟩ 2, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 2]⟩, (.c 0x6a4c#64), .fuel, 4, 4⟩
theorem shPair : (symRun {} (part 28 4) (pc 28) 4) = some shPair.res := by rfl
abbrev sbCap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x10) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 5) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 5#64⟩ 1]⟩, (.c 0x6a58#64), .fuel, 2, 2⟩
theorem sbCap : (symRun {} (part 33 2) (pc 33) 2) = some sbCap.res := by rfl
abbrev sbDigit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 8#64)), r9 := e0 }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 6) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 6#64⟩ 1]⟩, (.ite .ltu e0 (.reg .x25) (.c 0x6a18#64) (.c 0x6a6c#64)), .branch, 4, 4⟩
theorem sbDigit : (symRun {} (part 36 4) (pc 36) 4) = some sbDigit.res := by rfl
abbrev start.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r8 := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64)), r9 := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64)), r19 := (.c 0xb8020#64), r20 := (.c 0xa8000#64), r30 := (.c 0x25c0#64) }, [], []⟩, (.c 0x6a8c#64), .fuel, 8, 8⟩
theorem start : (symRun {} (part 40 8) (pc 40) 8) = some start.res := by rfl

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
