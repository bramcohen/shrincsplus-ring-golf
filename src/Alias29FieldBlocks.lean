import Alias29Reloc
import Alias29Sections
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
abbrev Here (im : Image) (base : Word) := CodeAt im base (unpack 32 283 CODE_decode_hmsg_fields)
def pc (base : Word) (n : Nat) := base + BitVec.ofNat 64 (4*n)
def post (base : Word) (i : Nat) (r : Result) (s : MachineState) :=
  r.st.toState s (r.pc.eval s + (pc base i - 4096#64))

theorem relocate (base a b : Word) :
    a + (base+b-4096#64) = base+(a+(b-4096#64)) := by
  simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_comm a base]

variable {im : Image} {base : Word}
def readHalf (s : MachineState) (off : Word) :=
  (s.setReg .x7 ((s.getHalfword (s.getReg .x7 + off)).zeroExtend 64)).setPC (s.pc+4)
def c0 := window CODE_decode_hmsg_fields 0 51
abbrev b0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1048#64))
  let e1 : E := (.bin .srl e0 (.c 14#64))
  let e2 : E := (.bin .divu e1 (.c 0x1491#64))
  let e3 : E := (.bin .remu e2 (.c 255#64))
  let e4 : E := (.ld (.c 0x1040#64))
  let e5 : E := (.bin .srl e4 (.c 29#64))
  let e6 : E := (.bin .sltu (.reg .x16) (.c 0x3c0#64))
  let e7 : E := (.bin .sltu (.reg .x12) (.c 0x138#64))
  let e8 : E := (.bin .add e6 e7)
  let e9 : E := (.bin .sub (.c 6#64) e8)
  let e10 : E := (.bin .sll (.c 0xffffffffffffffff#64) e9)
  let e11 : E := (.bin .xor e10 (.c 0xffffffffffffffff#64))
  let e12 : E := (.bin .and e5 e11)
  let e13 : E := (.ld (.c 0x1058#64))
  let e14 : E := (.bin .and e13 (.c 1#64))
  let e15 : E := (.bin .sll e14 (.c 45#64))
  let e16 : E := (.bin .and e4 (.c 0x1ff#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r6 := (.c 255#64), r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.c 0xffc000#64)), r14 := e4, r15 := (.bin .divu e2 (.c 255#64)), r16 := e3, r17 := (.c 0xffc000#64), r28 := e12, r29 := e15, r31 := (.c 0x10e0#64) }, [(⟨none, 0x1108#64⟩, (.bin .or (.bin .or (.bin .or (.bin .srl e4 (.c 35#64)) (.bin .srl (.bin .sll e0 (.c 50#64)) (.c 21#64))) (.bin .sll (.bin .and (.ld (.c 0x1050#64)) (.c 3#64)) (.c 43#64))) e15)), (⟨none, 0x1110#64⟩, e12), (⟨none, 0x1118#64⟩, e9), (⟨none, 0x10e0#64⟩, (.bin .or (.bin .or (.bin .or e16 (.bin .sll (.reg .x16) (.c 9#64))) (.bin .sll (.reg .x13) (.c 19#64))) (.bin .sll (.reg .x12) (.c 28#64)))), (⟨none, 0x1100#64⟩, (.reg .x12)), (⟨none, 0x10f8#64⟩, (.reg .x13)), (⟨none, 0x10f0#64⟩, (.reg .x16)), (⟨none, 0x10e8#64⟩, e16)], []⟩, (.c 0x10cc#64), .endOfCode, 51, 60⟩
theorem b0 : (symRun { noAlias := true } c0 4096#64 52) = some b0.res := by rfl
theorem run0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 0) (ho : b0.res.obligs s) :
    Steps im s 51 60 (post base 0 b0.res s) :=
  symRun_reloc b0 (by decide +kernel) (CodeAt_sub code 0 51 (by decide)) s hp ho
theorem jump0 (base : Word) (s : MachineState) :
    (post base 0 b0.res s).pc = pc base 51 := by
  change 4300#64 + (base+0#64-4096#64) = _
  rw [relocate];rfl

theorem half0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 51)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 51) [0x3d383#32] := CodeAt_sub code 51 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c1 := window CODE_decode_hmsg_fields 52 15
abbrev b1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x15) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r15 := (.bin .divu (.reg .x15) (.reg .x6)), r16 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x400#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x400#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x403#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x402#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x401#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x400#64⟩ 1]⟩, (.c 0x103c#64), .endOfCode, 15, 21⟩
theorem b1 : (symRun { noAlias := true } c1 4096#64 16) = some b1.res := by rfl
theorem run1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 52) (ho : b1.res.obligs s) :
    Steps im s 15 21 (post base 52 b1.res s) :=
  symRun_reloc b1 (by decide +kernel) (CodeAt_sub code 52 15 (by decide)) s hp ho
theorem jump1 (base : Word) (s : MachineState) :
    (post base 52 b1.res s).pc = pc base 67 := by
  change 4156#64 + (base+208#64-4096#64) = _
  rw [relocate];rfl

theorem half1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 67)
    (ho : accessValid (s.getReg .x7 + 510) 2 = true) :
    Steps im s 1 1 (readHalf s 510) := by
  have h : CodeAt im (pc base 67) [0x1fe3d383#32] := CodeAt_sub code 67 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 510)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 510) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c2 := window CODE_decode_hmsg_fields 68 16
abbrev b2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x15) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.c 0xffdf18#64)), r16 := e0, r17 := (.c 0xffdf18#64), r28 := e4 }, [(⟨(some (.reg .x5)), 0x400#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x400#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x407#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x406#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x405#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x404#64⟩ 1]⟩, (.c 0x1040#64), .endOfCode, 16, 19⟩
theorem b2 : (symRun { noAlias := true } c2 4096#64 17) = some b2.res := by rfl
theorem run2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 68) (ho : b2.res.obligs s) :
    Steps im s 16 19 (post base 68 b2.res s) :=
  symRun_reloc b2 (by decide +kernel) (CodeAt_sub code 68 16 (by decide)) s hp ho
theorem jump2 (base : Word) (s : MachineState) :
    (post base 68 b2.res s).pc = pc base 84 := by
  change 4160#64 + (base+272#64-4096#64) = _
  rw [relocate];rfl

theorem half2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 84)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 84) [0x3d383#32] := CodeAt_sub code 84 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c3 := window CODE_decode_hmsg_fields 85 38
abbrev b3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 80#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 2#64))
  let e3 : E := (.ld (.c 0xfffc88#64))
  let e4 : E := (.bin .remu e2 e3)
  let e5 : E := (.bin .add (.reg .x5) (.c 88#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .srl e6 (.c 1#64))
  let e8 : E := (.bin .remu e7 e3)
  let e9 : E := (.bin .mul e8 e3)
  let e10 : E := (.bin .add e4 e9)
  let e11 : E := (.bin .sll e10 (.c 16#64))
  let e12 : E := (.bin .srl e11 (.c 16#64))
  let e13 : E := (.bin .mulhu e8 e3)
  let e14 : E := (.bin .sltu e10 e9)
  let e15 : E := (.bin .add e13 e14)
  let e16 : E := (.bin .sll e15 (.c 16#64))
  let e17 : E := (.bin .srl e10 (.c 48#64))
  let e18 : E := (.bin .or e16 e17)
  let e19 : E := (.bin .remu e18 (.c 0x5a5#64))
  let e20 : E := (.bin .sll e19 (.c 48#64))
  let e21 : E := (.bin .or e12 e20)
  let e22 : E := (.bin .remu e21 (.c 0x5a5#64))
  let e23 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e24 : E := (.bin .srl e23 (.c 4#64))
  let e25 : E := (.bin .and e24 (.c 31#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x5a5#64), r7 := (.bin .add (.bin .sll e22 (.c 1#64)) (.c 0xffc3fc#64)), r14 := (.bin .divu e21 (.c 0x5a5#64)), r15 := e22, r16 := (.bin .divu e18 (.c 0x5a5#64)), r17 := (.c 0xffc3fc#64), r28 := e25 }, [(⟨(some (.reg .x5)), 0x428#64⟩, (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x428#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e23 (.c 15#64))) e25))], [.ne ⟨none, 0xfffc88#64⟩ ⟨(some (.reg .x5)), 0x428#64⟩, .valid ⟨(some (.reg .x5)), 88#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8, .valid ⟨(some (.reg .x5)), 0x42e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x42d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x42c#64⟩ 1]⟩, (.c 0x1098#64), .endOfCode, 38, 62⟩
theorem b3 : (symRun { noAlias := true } c3 4096#64 39) = some b3.res := by rfl
theorem run3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) (ho : b3.res.obligs s) :
    Steps im s 38 62 (post base 85 b3.res s) :=
  symRun_reloc b3 (by decide +kernel) (CodeAt_sub code 85 38 (by decide)) s hp ho
theorem jump3 (base : Word) (s : MachineState) :
    (post base 85 b3.res s).pc = pc base 123 := by
  change 4248#64 + (base+340#64-4096#64) = _
  rw [relocate];rfl

theorem half3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 123)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 123) [0x3d383#32] := CodeAt_sub code 123 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c4 := window CODE_decode_hmsg_fields 124 19
abbrev b4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x408#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x408#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x40b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x409#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x408#64⟩ 1]⟩, (.c 0x104c#64), .endOfCode, 19, 31⟩
theorem b4 : (symRun { noAlias := true } c4 4096#64 20) = some b4.res := by rfl
theorem run4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 124) (ho : b4.res.obligs s) :
    Steps im s 19 31 (post base 124 b4.res s) :=
  symRun_reloc b4 (by decide +kernel) (CodeAt_sub code 124 19 (by decide)) s hp ho
theorem jump4 (base : Word) (s : MachineState) :
    (post base 124 b4.res s).pc = pc base 143 := by
  change 4172#64 + (base+496#64-4096#64) = _
  rw [relocate];rfl

theorem half4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 143)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 143) [0x3d383#32] := CodeAt_sub code 143 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c5 := window CODE_decode_hmsg_fields 144 19
abbrev b5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x408#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x408#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x40f#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x40c#64⟩ 1]⟩, (.c 0x104c#64), .endOfCode, 19, 31⟩
theorem b5 : (symRun { noAlias := true } c5 4096#64 20) = some b5.res := by rfl
theorem run5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 144) (ho : b5.res.obligs s) :
    Steps im s 19 31 (post base 144 b5.res s) :=
  symRun_reloc b5 (by decide +kernel) (CodeAt_sub code 144 19 (by decide)) s hp ho
theorem jump5 (base : Word) (s : MachineState) :
    (post base 144 b5.res s).pc = pc base 163 := by
  change 4172#64 + (base+576#64-4096#64) = _
  rw [relocate];rfl

theorem half5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 163)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 163) [0x3d383#32] := CodeAt_sub code 163 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c6 := window CODE_decode_hmsg_fields 164 19
abbrev b6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x410#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x410#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x413#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x412#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x411#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x410#64⟩ 1]⟩, (.c 0x104c#64), .endOfCode, 19, 31⟩
theorem b6 : (symRun { noAlias := true } c6 4096#64 20) = some b6.res := by rfl
theorem run6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 164) (ho : b6.res.obligs s) :
    Steps im s 19 31 (post base 164 b6.res s) :=
  symRun_reloc b6 (by decide +kernel) (CodeAt_sub code 164 19 (by decide)) s hp ho
theorem jump6 (base : Word) (s : MachineState) :
    (post base 164 b6.res s).pc = pc base 183 := by
  change 4172#64 + (base+656#64-4096#64) = _
  rw [relocate];rfl

theorem half6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 183)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 183) [0x3d383#32] := CodeAt_sub code 183 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c7 := window CODE_decode_hmsg_fields 184 19
abbrev b7.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x410#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x410#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x417#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x416#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x415#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x414#64⟩ 1]⟩, (.c 0x104c#64), .endOfCode, 19, 31⟩
theorem b7 : (symRun { noAlias := true } c7 4096#64 20) = some b7.res := by rfl
theorem run7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 184) (ho : b7.res.obligs s) :
    Steps im s 19 31 (post base 184 b7.res s) :=
  symRun_reloc b7 (by decide +kernel) (CodeAt_sub code 184 19 (by decide)) s hp ho
theorem jump7 (base : Word) (s : MachineState) :
    (post base 184 b7.res s).pc = pc base 203 := by
  change 4172#64 + (base+736#64-4096#64) = _
  rw [relocate];rfl

theorem half7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 203)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 203) [0x3d383#32] := CodeAt_sub code 203 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c8 := window CODE_decode_hmsg_fields 204 15
abbrev b8.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x418#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x418#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x41b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x419#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x418#64⟩ 1]⟩, (.c 0x103c#64), .endOfCode, 15, 21⟩
theorem b8 : (symRun { noAlias := true } c8 4096#64 16) = some b8.res := by rfl
theorem run8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 204) (ho : b8.res.obligs s) :
    Steps im s 15 21 (post base 204 b8.res s) :=
  symRun_reloc b8 (by decide +kernel) (CodeAt_sub code 204 15 (by decide)) s hp ho
theorem jump8 (base : Word) (s : MachineState) :
    (post base 204 b8.res s).pc = pc base 219 := by
  change 4156#64 + (base+816#64-4096#64) = _
  rw [relocate];rfl

theorem half8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 219)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 219) [0x3d383#32] := CodeAt_sub code 219 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c9 := window CODE_decode_hmsg_fields 220 18
abbrev b9.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.c 0x7e9#64))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x7e9#64), r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.c 0xffcf46#64)), r14 := (.bin .divu (.reg .x14) (.c 0x7e9#64)), r15 := e0, r17 := (.c 0xffcf46#64), r28 := e4 }, [(⟨(some (.reg .x5)), 0x418#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x418#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x41f#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x41c#64⟩ 1]⟩, (.c 0x1048#64), .endOfCode, 18, 24⟩
theorem b9 : (symRun { noAlias := true } c9 4096#64 19) = some b9.res := by rfl
theorem run9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 220) (ho : b9.res.obligs s) :
    Steps im s 18 24 (post base 220 b9.res s) :=
  symRun_reloc b9 (by decide +kernel) (CodeAt_sub code 220 18 (by decide)) s hp ho
theorem jump9 (base : Word) (s : MachineState) :
    (post base 220 b9.res s).pc = pc base 238 := by
  change 4168#64 + (base+880#64-4096#64) = _
  rw [relocate];rfl

theorem half9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 238)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 238) [0x3d383#32] := CodeAt_sub code 238 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c10 := window CODE_decode_hmsg_fields 239 15
abbrev b10.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x420#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x420#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x423#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x422#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x421#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x420#64⟩ 1]⟩, (.c 0x103c#64), .endOfCode, 15, 21⟩
theorem b10 : (symRun { noAlias := true } c10 4096#64 16) = some b10.res := by rfl
theorem run10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 239) (ho : b10.res.obligs s) :
    Steps im s 15 21 (post base 239 b10.res s) :=
  symRun_reloc b10 (by decide +kernel) (CodeAt_sub code 239 15 (by decide)) s hp ho
theorem jump10 (base : Word) (s : MachineState) :
    (post base 239 b10.res s).pc = pc base 254 := by
  change 4156#64 + (base+956#64-4096#64) = _
  rw [relocate];rfl

theorem half10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 254)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 254) [0x3d383#32] := CodeAt_sub code 254 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c11 := window CODE_decode_hmsg_fields 255 15
abbrev b11.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x420#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x420#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x427#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x426#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x425#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x424#64⟩ 1]⟩, (.c 0x103c#64), .endOfCode, 15, 21⟩
theorem b11 : (symRun { noAlias := true } c11 4096#64 16) = some b11.res := by rfl
theorem run11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 255) (ho : b11.res.obligs s) :
    Steps im s 15 21 (post base 255 b11.res s) :=
  symRun_reloc b11 (by decide +kernel) (CodeAt_sub code 255 15 (by decide)) s hp ho
theorem jump11 (base : Word) (s : MachineState) :
    (post base 255 b11.res s).pc = pc base 270 := by
  change 4156#64 + (base+1020#64-4096#64) = _
  rw [relocate];rfl

theorem half11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 270)
    (ho : accessValid (s.getReg .x7 + 0) 2 = true) :
    Steps im s 1 1 (readHalf s 0) := by
  have h : CodeAt im (pc base 270) [0x3d383#32] := CodeAt_sub code 270 1 (by decide)
  have d : fetch im s = some (.base (.LHU .x7 .x7 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 0) (by rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ho]
  rfl
def c12 := window CODE_decode_hmsg_fields 271 11
abbrev b12.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e1 : E := (.bin .srl e0 (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .and e2 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := e2, r28 := e3 }, [(⟨(some (.reg .x5)), 0x428#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x428#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e0 (.c 15#64))) (.bin .and e1 (.c 15#64))) e3))], [.valid ⟨(some (.reg .x5)), 0x42b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x42a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x429#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x428#64⟩ 1]⟩, (.c 0x102c#64), .endOfCode, 11, 11⟩
theorem b12 : (symRun { noAlias := true } c12 4096#64 12) = some b12.res := by rfl
theorem run12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 271) (ho : b12.res.obligs s) :
    Steps im s 11 11 (post base 271 b12.res s) :=
  symRun_reloc b12 (by decide +kernel) (CodeAt_sub code 271 11 (by decide)) s hp ho
theorem jump12 (base : Word) (s : MachineState) :
    (post base 271 b12.res s).pc = pc base 282 := by
  change 4140#64 + (base+1084#64-4096#64) = _
  rw [relocate];rfl
#print axioms run0
#print axioms run3
#print axioms half1
end Alias29.Images.Fields
