import Alias29CheckBlocks
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 200000
set_option maxRecDepth 3400
abbrev Answer := Option (Word × Word × Word × Word)
def result (n width radix col row mark slot : Word) : Answer :=
  let j := rv64_divu n radix
  some (mark, col + rv64_remu j width, slot, row + rv64_divu j width)
def rect2 (n m y : Word) : Answer :=
  if BitVec.ult n 78720000 then result n 960 820 0 312 m y
  else result (n-78720000) 32 828 960 312 m y
def rect1 (n m y : Word) : Answer :=
  if BitVec.ult n 8186880 then result n 32 820 960 0 m y
  else rect2 (n-8186880) m y
def rect0 (n m y : Word) : Answer :=
  if BitVec.ult n 223142400 then result n 960 745 0 0 m y
  else rect1 (n-223142400) m y
def fastIndex (v raw carry unit : Word) :=
  let i := rv64_remu (rv64_divu carry unit) 29 * 10782720
  let j := i + ((raw >>> (18 : Nat)) &&& 127) + (rv64_remu v 39 <<< (7 : Nat))
  let k := (rv64_remu (rv64_divu v 39) 135 <<< (4 : Nat)) + ((raw >>> (25 : Nat)) &&& 15)
  j+k*4992
def output (v raw carry unit : Word) :=
  rect0 (fastIndex v raw carry unit) (rv64_remu carry unit) ((raw >>> (9 : Nat)) &&& 511)
def carry (s : MachineState) (base v z : Word) :=
  rv64_divu v (s.getMem (base+16)) * s.getMem (base+32) + rv64_divu z (s.getMem (base+24))
def last (s : MachineState) (base v z raw : Word) :=
  let q := carry s base v z
  if !BitVec.ult q (s.getMem (base + 40)) then none else output v raw q (s.getMem (base+48))
def last2 (s : MachineState) (base v z raw : Word) :=
  if !BitVec.ult z (s.getMem (base+56)) then none else last s base v z raw
def last3 (s : MachineState) (base v w z raw : Word) :=
  if !BitVec.ult w (s.getMem (base+8)) then none else last2 s base v z raw
def A0 (s : MachineState) :=
  let v := s.getMem 4168 >>> (14 : Nat)
  if !BitVec.ult v (s.getMem 16776304) then none else
    last3 s 16776304 v (s.getMem 4176 >>> (2 : Nat)) (s.getMem 4184 >>> (1 : Nat)) (s.getMem 4160)
def A1 (s : MachineState) := last3 s (s.getReg .x6) (s.getReg .x14)
    (s.getMem (s.getReg .x5 + 80) >>> (2 : Nat)) (s.getMem (s.getReg .x5 + 88) >>> (1 : Nat)) (s.getMem (s.getReg .x5 + 64))
def A2 (s : MachineState) := last2 s (s.getReg .x6) (s.getReg .x14)
    (s.getMem (s.getReg .x5 + 88) >>> (1 : Nat)) (s.getMem (s.getReg .x5 + 64))
def A3 (s : MachineState) := last s (s.getReg .x6) (s.getReg .x14) (s.getReg .x16) (s.getMem (s.getReg .x5 + 64))
def A4 (s : MachineState) := output (s.getReg .x14) (s.getMem (s.getReg .x5 + 64)) (s.getReg .x28) (s.getMem (s.getReg .x6+48))
def A5 (s : MachineState) := rect1 (s.getReg .x28 - s.getReg .x7) (s.getReg .x11) (s.getReg .x13)
def A6 (s : MachineState) := rect2 (s.getReg .x28 - s.getReg .x7) (s.getReg .x11) (s.getReg .x13)
def A7 (s : MachineState) := result (s.getReg .x28 - s.getReg .x7) 32 828 960 312 (s.getReg .x11) (s.getReg .x13)
def A8 (s : MachineState) := result (s.getReg .x28) 960 820 0 312 (s.getReg .x11) (s.getReg .x13)
def A9 (s : MachineState) := result (s.getReg .x28) 32 820 960 0 (s.getReg .x11) (s.getReg .x13)
def A10 (s : MachineState) := result (s.getReg .x28) 960 745 0 0 (s.getReg .x11) (s.getReg .x13)
def A11 (s : MachineState) := result (s.getReg .x28) (s.getReg .x7) (s.getReg .x6)
  (s.getReg .x16) (s.getReg .x12) (s.getReg .x11) (s.getReg .x13)
def A12 (_ : MachineState) : Answer := none

theorem transition {x y : Answer} {p c d : Word} {test : Bool}
    (hp : p = if test then c else d) (hn : c ≠ d) (h : Answer)
    (he : h = if test then x else y) : (p = c → h = x) ∧ (p = d → h = y) := by
  rw [hp,he]
  split <;> simp_all [Ne.symm hn]
theorem flow0 (base : Word) (s : MachineState) :
    (b0.res.pc.eval s = 4464#64 → A0 s = A12 (post base 0 b0.res s)) ∧
    (b0.res.pc.eval s = 4124#64 → A0 s = A1 (post base 0 b0.res s)) := by
  exact transition (c:=4464#64) (d:=4124#64) (test:=_) rfl (by decide) _ rfl
theorem flow1 (base : Word) (s : MachineState) :
    (b1.res.pc.eval s = 4436#64 → A1 s = A12 (post base 7 b1.res s)) ∧
    (b1.res.pc.eval s = 4112#64 → A1 s = A2 (post base 7 b1.res s)) := by
  exact transition (c:=4436#64) (d:=4112#64) (test:=_) rfl (by decide) _ rfl
theorem flow2 (base : Word) (s : MachineState) :
    (b2.res.pc.eval s = 4420#64 → A2 s = A12 (post base 11 b2.res s)) ∧
    (b2.res.pc.eval s = 4112#64 → A2 s = A3 (post base 11 b2.res s)) := by
  exact transition (c:=4420#64) (d:=4112#64) (test:=_) rfl (by decide) _ rfl
theorem flow3 (base : Word) (s : MachineState) :
    (b3.res.pc.eval s = 4404#64 → A3 s = A12 (post base 15 b3.res s)) ∧
    (b3.res.pc.eval s = 4132#64 → A3 s = A4 (post base 15 b3.res s)) := by
  exact transition (c:=4404#64) (d:=4132#64) (test:=_) rfl (by decide) _ rfl
theorem flow4 (base : Word) (s : MachineState) :
    (b4.res.pc.eval s = 4320#64 → A4 s = A10 (post base 24 b4.res s)) ∧
    (b4.res.pc.eval s = 4224#64 → A4 s = A5 (post base 24 b4.res s)) := by
  exact transition (c:=4320#64) (d:=4224#64) (test:=_) rfl (by decide) _ rfl
theorem flow5 (base : Word) (s : MachineState) :
    (b5.res.pc.eval s = 4172#64 → A5 s = A9 (post base 56 b5.res s)) ∧
    (b5.res.pc.eval s = 4112#64 → A5 s = A6 (post base 56 b5.res s)) := by
  exact transition (c:=4172#64) (d:=4112#64) (test:=_) rfl (by decide) _ rfl
theorem flow6 (base : Word) (s : MachineState) :
    (b6.res.pc.eval s = 4136#64 → A6 s = A8 (post base 60 b6.res s)) ∧
    (b6.res.pc.eval s = 4112#64 → A6 s = A7 (post base 60 b6.res s)) := by
  exact transition (c:=4136#64) (d:=4112#64) (test:=_) rfl (by decide) _ rfl
theorem flow7 (base : Word) (s : MachineState) : A7 s = A11 (post base 64 b7.res s) := rfl
theorem flow8 (base : Word) (s : MachineState) : A8 s = A11 (post base 70 b8.res s) := rfl
theorem flow9 (base : Word) (s : MachineState) : A9 s = A11 (post base 75 b9.res s) := rfl
theorem flow10 (base : Word) (s : MachineState) : A10 s = A11 (post base 80 b10.res s) := rfl
#print axioms flow4
end Alias29.Images.Check
