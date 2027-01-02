import Alias29Reloc
import Alias29Sections
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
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
abbrev b0.res : Result :=
  let e0 := (.ld (zC 0x1048))
  let e1 := (zG e0 (zC 14))
  let e2 := (.bin .divu e1 (zC 0x1491))
  let e3 := (.bin .remu e2 (zC 255))
  let e4 := (.ld (zC 0x1040))
  let e5 := (zG e4 (zC 29))
  let e6 := (zT (zR .x16) (zC 0x3c0))
  let e7 := (zT (zR .x12) (zC 0x138))
  let e8 := (zA e6 e7)
  let e9 := (zS (zC 6) e8)
  let e10 := (zL (zC 0xffffffffffffffff) e9)
  let e11 := (zX e10 (zC 0xffffffffffffffff))
  let e12 := (zN e5 e11)
  let e13 := (.ld (zC 0x1058))
  let e14 := (zN e13 (zC 1))
  let e15 := (zL e14 (zC 45))
  let e16 := (zN e4 (zC 0x1ff))
  ⟨⟨{ RegFile.init with r5 := (zC 0x1000), r6 := (zC 255), r7 := (zA (zL e3 (zC 1)) (zC 0xffc000)), r14 := e4, r15 := (.bin .divu e2 (zC 255)), r16 := e3, r17 := (zC 0xffc000), r28 := e12, r29 := e15, r31 := (zC 0x10e0) }, [((zZ 0x1108), (zO (zO (zO (zG e4 (zC 35)) (zG (zL e0 (zC 50)) (zC 21))) (zL (zN (.ld (zC 0x1050)) (zC 3)) (zC 43))) e15)), ((zZ 0x1110), e12), ((zZ 0x1118), e9), ((zZ 0x10e0), (zO (zO (zO e16 (zL (zR .x16) (zC 9))) (zL (zR .x13) (zC 19))) (zL (zR .x12) (zC 28)))), ((zZ 0x1100), (zR .x12)), ((zZ 0x10f8), (zR .x13)), ((zZ 0x10f0), (zR .x16)), ((zZ 0x10e8), e16)], []⟩, (zC 0x10cc), .endOfCode, 51, 60⟩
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
abbrev b1.res : Result :=
  let e0 := (.bin .remu (zR .x15) (zR .x6))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e0 (zC 1)) (zR .x17)), r15 := (.bin .divu (zR .x15) (zR .x6)), r16 := e0, r28 := e4 }, [((zM .x5 0x400), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x400))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x403) 1, .valid (zM .x5 0x402) 1, .valid (zM .x5 0x401) 1, .align8 (zR .x5), .valid (zM .x5 0x400) 1]⟩, (zC 0x103c), .endOfCode, 15, 21⟩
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
abbrev b2.res : Result :=
  let e0 := (.bin .remu (zR .x15) (zR .x6))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e0 (zC 1)) (zC 0xffdf18)), r16 := e0, r17 := (zC 0xffdf18), r28 := e4 }, [((zM .x5 0x400), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x400))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x407) 1, .valid (zM .x5 0x406) 1, .valid (zM .x5 0x405) 1, .align8 (zR .x5), .valid (zM .x5 0x404) 1]⟩, (zC 0x1040), .endOfCode, 16, 19⟩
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
abbrev b3.res : Result :=
  let e0 := (zA (zR .x5) (zC 80))
  let e1 := (.ld e0)
  let e2 := (zG e1 (zC 2))
  let e3 := (.ld (zC 0xfffc88))
  let e4 := (.bin .remu e2 e3)
  let e5 := (zA (zR .x5) (zC 88))
  let e6 := (.ld e5)
  let e7 := (zG e6 (zC 1))
  let e8 := (.bin .remu e7 e3)
  let e9 := (zU e8 e3)
  let e10 := (zA e4 e9)
  let e11 := (zL e10 (zC 16))
  let e12 := (zG e11 (zC 16))
  let e13 := (.bin .mulhu e8 e3)
  let e14 := (zT e10 e9)
  let e15 := (zA e13 e14)
  let e16 := (zL e15 (zC 16))
  let e17 := (zG e10 (zC 48))
  let e18 := (zO e16 e17)
  let e19 := (.bin .remu e18 (zC 0x5a5))
  let e20 := (zL e19 (zC 48))
  let e21 := (zO e12 e20)
  let e22 := (.bin .remu e21 (zC 0x5a5))
  let e23 := (zG (zR .x7) (zC 4))
  let e24 := (zG e23 (zC 4))
  let e25 := (zN e24 (zC 31))
  ⟨⟨{ RegFile.init with r6 := (zC 0x5a5), r7 := (zA (zL e22 (zC 1)) (zC 0xffc3fc)), r14 := (.bin .divu e21 (zC 0x5a5)), r15 := e22, r16 := (.bin .divu e18 (zC 0x5a5)), r17 := (zC 0xffc3fc), r28 := e25 }, [((zM .x5 0x428), (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x428))) (zN (zR .x7) (zC 15))) (zN e23 (zC 15))) e25))], [.ne (zZ 0xfffc88) (zM .x5 0x428), zV .x5 88, zV .x5 80, .valid (zM .x5 0x42e) 1, .valid (zM .x5 0x42d) 1, .align8 (zR .x5), .valid (zM .x5 0x42c) 1]⟩, (zC 0x1098), .endOfCode, 38, 62⟩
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
abbrev b4.res : Result :=
  let e0 := (.bin .remu (zR .x16) (zR .x6))
  let e1 := (zL e0 (zC 48))
  let e2 := (zO (zR .x14) e1)
  let e3 := (.bin .remu e2 (zR .x6))
  let e4 := (zG (zR .x7) (zC 4))
  let e5 := (zG e4 (zC 4))
  let e6 := (zG e5 (zC 4))
  let e7 := (zN e6 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e3 (zC 1)) (zR .x17)), r14 := (.bin .divu e2 (zR .x6)), r15 := e3, r16 := (.bin .divu (zR .x16) (zR .x6)), r28 := e7 }, [((zM .x5 0x408), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x408))) (zN (zR .x7) (zC 15))) (zN e4 (zC 15))) (zN e5 (zC 15))) e7))], [.valid (zM .x5 0x40b) 1, .valid (zM .x5 0x40a) 1, .valid (zM .x5 0x409) 1, .align8 (zR .x5), .valid (zM .x5 0x408) 1]⟩, (zC 0x104c), .endOfCode, 19, 31⟩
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
abbrev b5.res : Result :=
  let e0 := (.bin .remu (zR .x16) (zR .x6))
  let e1 := (zL e0 (zC 48))
  let e2 := (zO (zR .x14) e1)
  let e3 := (.bin .remu e2 (zR .x6))
  let e4 := (zG (zR .x7) (zC 4))
  let e5 := (zG e4 (zC 4))
  let e6 := (zG e5 (zC 4))
  let e7 := (zN e6 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e3 (zC 1)) (zR .x17)), r14 := (.bin .divu e2 (zR .x6)), r15 := e3, r16 := (.bin .divu (zR .x16) (zR .x6)), r28 := e7 }, [((zM .x5 0x408), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x408))) (zN (zR .x7) (zC 15))) (zN e4 (zC 15))) (zN e5 (zC 15))) e7))], [.valid (zM .x5 0x40f) 1, .valid (zM .x5 0x40e) 1, .valid (zM .x5 0x40d) 1, .align8 (zR .x5), .valid (zM .x5 0x40c) 1]⟩, (zC 0x104c), .endOfCode, 19, 31⟩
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
abbrev b6.res : Result :=
  let e0 := (.bin .remu (zR .x16) (zR .x6))
  let e1 := (zL e0 (zC 48))
  let e2 := (zO (zR .x14) e1)
  let e3 := (.bin .remu e2 (zR .x6))
  let e4 := (zG (zR .x7) (zC 4))
  let e5 := (zG e4 (zC 4))
  let e6 := (zG e5 (zC 4))
  let e7 := (zN e6 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e3 (zC 1)) (zR .x17)), r14 := (.bin .divu e2 (zR .x6)), r15 := e3, r16 := (.bin .divu (zR .x16) (zR .x6)), r28 := e7 }, [((zM .x5 0x410), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x410))) (zN (zR .x7) (zC 15))) (zN e4 (zC 15))) (zN e5 (zC 15))) e7))], [.valid (zM .x5 0x413) 1, .valid (zM .x5 0x412) 1, .valid (zM .x5 0x411) 1, .align8 (zR .x5), .valid (zM .x5 0x410) 1]⟩, (zC 0x104c), .endOfCode, 19, 31⟩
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
abbrev b7.res : Result :=
  let e0 := (.bin .remu (zR .x16) (zR .x6))
  let e1 := (zL e0 (zC 48))
  let e2 := (zO (zR .x14) e1)
  let e3 := (.bin .remu e2 (zR .x6))
  let e4 := (zG (zR .x7) (zC 4))
  let e5 := (zG e4 (zC 4))
  let e6 := (zG e5 (zC 4))
  let e7 := (zN e6 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e3 (zC 1)) (zR .x17)), r14 := (.bin .divu e2 (zR .x6)), r15 := e3, r16 := (.bin .divu (zR .x16) (zR .x6)), r28 := e7 }, [((zM .x5 0x410), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x410))) (zN (zR .x7) (zC 15))) (zN e4 (zC 15))) (zN e5 (zC 15))) e7))], [.valid (zM .x5 0x417) 1, .valid (zM .x5 0x416) 1, .valid (zM .x5 0x415) 1, .align8 (zR .x5), .valid (zM .x5 0x414) 1]⟩, (zC 0x104c), .endOfCode, 19, 31⟩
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
abbrev b8.res : Result :=
  let e0 := (.bin .remu (zR .x14) (zR .x6))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e0 (zC 1)) (zR .x17)), r14 := (.bin .divu (zR .x14) (zR .x6)), r15 := e0, r28 := e4 }, [((zM .x5 0x418), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x418))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x41b) 1, .valid (zM .x5 0x41a) 1, .valid (zM .x5 0x419) 1, .align8 (zR .x5), .valid (zM .x5 0x418) 1]⟩, (zC 0x103c), .endOfCode, 15, 21⟩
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
abbrev b9.res : Result :=
  let e0 := (.bin .remu (zR .x14) (zC 0x7e9))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r6 := (zC 0x7e9), r7 := (zA (zL e0 (zC 1)) (zC 0xffcf46)), r14 := (.bin .divu (zR .x14) (zC 0x7e9)), r15 := e0, r17 := (zC 0xffcf46), r28 := e4 }, [((zM .x5 0x418), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x418))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x41f) 1, .valid (zM .x5 0x41e) 1, .valid (zM .x5 0x41d) 1, .align8 (zR .x5), .valid (zM .x5 0x41c) 1]⟩, (zC 0x1048), .endOfCode, 18, 24⟩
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
abbrev b10.res : Result :=
  let e0 := (.bin .remu (zR .x14) (zR .x6))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e0 (zC 1)) (zR .x17)), r14 := (.bin .divu (zR .x14) (zR .x6)), r15 := e0, r28 := e4 }, [((zM .x5 0x420), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x420))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x423) 1, .valid (zM .x5 0x422) 1, .valid (zM .x5 0x421) 1, .align8 (zR .x5), .valid (zM .x5 0x420) 1]⟩, (zC 0x103c), .endOfCode, 15, 21⟩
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
abbrev b11.res : Result :=
  let e0 := (.bin .remu (zR .x14) (zR .x6))
  let e1 := (zG (zR .x7) (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zG e2 (zC 4))
  let e4 := (zN e3 (zC 15))
  ⟨⟨{ RegFile.init with r7 := (zA (zL e0 (zC 1)) (zR .x17)), r14 := (.bin .divu (zR .x14) (zR .x6)), r15 := e0, r28 := e4 }, [((zM .x5 0x420), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (zA (zR .x5) (zC 0x420))) (zN (zR .x7) (zC 15))) (zN e1 (zC 15))) (zN e2 (zC 15))) e4))], [.valid (zM .x5 0x427) 1, .valid (zM .x5 0x426) 1, .valid (zM .x5 0x425) 1, .align8 (zR .x5), .valid (zM .x5 0x424) 1]⟩, (zC 0x103c), .endOfCode, 15, 21⟩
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
abbrev b12.res : Result :=
  let e0 := (zG (zR .x7) (zC 4))
  let e1 := (zG e0 (zC 4))
  let e2 := (zG e1 (zC 4))
  let e3 := (zN e2 (zC 15))
  ⟨⟨{ RegFile.init with r7 := e2, r28 := e3 }, [((zM .x5 0x428), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (zA (zR .x5) (zC 0x428))) (zN (zR .x7) (zC 15))) (zN e0 (zC 15))) (zN e1 (zC 15))) e3))], [.valid (zM .x5 0x42b) 1, .valid (zM .x5 0x42a) 1, .valid (zM .x5 0x429) 1, .align8 (zR .x5), .valid (zM .x5 0x428) 1]⟩, (zC 0x102c), .endOfCode, 11, 11⟩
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
