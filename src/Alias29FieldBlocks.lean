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
abbrev b0.res : Result := eval% ((symRun { noAlias := true } c0 4096#64 52).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b0 : (symRun { noAlias := true } c0 4096#64 52) = some b0.res := Eq.refl (some b0.res)
#print axioms b0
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
abbrev b1.res : Result := eval% ((symRun { noAlias := true } c1 4096#64 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b1 : (symRun { noAlias := true } c1 4096#64 16) = some b1.res := Eq.refl (some b1.res)
#print axioms b1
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
abbrev b2.res : Result := eval% ((symRun { noAlias := true } c2 4096#64 17).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b2 : (symRun { noAlias := true } c2 4096#64 17) = some b2.res := Eq.refl (some b2.res)
#print axioms b2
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
abbrev b3.res : Result := eval% ((symRun { noAlias := true } c3 4096#64 39).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b3 : (symRun { noAlias := true } c3 4096#64 39) = some b3.res := Eq.refl (some b3.res)
#print axioms b3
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
abbrev b4.res : Result := eval% ((symRun { noAlias := true } c4 4096#64 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b4 : (symRun { noAlias := true } c4 4096#64 20) = some b4.res := Eq.refl (some b4.res)
#print axioms b4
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
abbrev b5.res : Result := eval% ((symRun { noAlias := true } c5 4096#64 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b5 : (symRun { noAlias := true } c5 4096#64 20) = some b5.res := Eq.refl (some b5.res)
#print axioms b5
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
abbrev b6.res : Result := eval% ((symRun { noAlias := true } c6 4096#64 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b6 : (symRun { noAlias := true } c6 4096#64 20) = some b6.res := Eq.refl (some b6.res)
#print axioms b6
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
abbrev b7.res : Result := eval% ((symRun { noAlias := true } c7 4096#64 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b7 : (symRun { noAlias := true } c7 4096#64 20) = some b7.res := Eq.refl (some b7.res)
#print axioms b7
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
abbrev b8.res : Result := eval% ((symRun { noAlias := true } c8 4096#64 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b8 : (symRun { noAlias := true } c8 4096#64 16) = some b8.res := Eq.refl (some b8.res)
#print axioms b8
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
abbrev b9.res : Result := eval% ((symRun { noAlias := true } c9 4096#64 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b9 : (symRun { noAlias := true } c9 4096#64 19) = some b9.res := Eq.refl (some b9.res)
#print axioms b9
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
abbrev b10.res : Result := eval% ((symRun { noAlias := true } c10 4096#64 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b10 : (symRun { noAlias := true } c10 4096#64 16) = some b10.res := Eq.refl (some b10.res)
#print axioms b10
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
abbrev b11.res : Result := eval% ((symRun { noAlias := true } c11 4096#64 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b11 : (symRun { noAlias := true } c11 4096#64 16) = some b11.res := Eq.refl (some b11.res)
#print axioms b11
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
abbrev b12.res : Result := eval% ((symRun { noAlias := true } c12 4096#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b12 : (symRun { noAlias := true } c12 4096#64 12) = some b12.res := Eq.refl (some b12.res)
#print axioms b12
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
