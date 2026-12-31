import Alias29Blocks

namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
def forbidden (s : MachineState) (base key : Word) :=
  ((s.getMem (((key >>> (6 : Nat)) <<< (3 : Nat)) + base)) >>> (key.toNat % 64)) &&& 1
def slot (row raw : Word) :=
  (row <<< (9 : Nat)) ||| ((raw >>> (9 : Nat)) &&& 511)
def clearPair (s : MachineState) (row raw : Word) :=
  if forbidden s 393216 row != 0 then false else
  if forbidden s 397312 (slot row raw) == 0 then true else false
def hit (s : MachineState) (row raw mark : Word) :=
  if (row >>> (8 : Nat)) != 0 then
    if mark != s.getReg .x22 then false else clearPair s row raw
  else
    if mark != s.getReg .x23 then false else clearPair s row raw
def zone2 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 78720000 then hit s (312 + rv64_divu n 787200) raw mark
  else hit s (312 + rv64_divu (n - 78720000) 26496) raw mark
def zone1 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 8186880 then hit s (0 + rv64_divu n 26240) raw mark
  else zone2 s (n - 8186880) raw mark
def zone0 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 223142400 then hit s (0 + rv64_divu n 715200) raw mark
  else zone1 s (n - 223142400) raw mark
def index (u tab raw stride : Word) :=
  u + tab + ((raw >>> (18 : Nat)) &&& 127) + (((raw >>> (25 : Nat)) &&& 15)*stride)
def positioned (s : MachineState) (q v raw : Word) :=
  let u := rv64_remu (rv64_divu q (s.getReg .x24)) 29 * s.getReg .x25
  let addr := (rv64_remu v (s.getReg .x26) <<< (2 : Nat)) + s.getReg .x1
  let tab := (s.getWord32 addr).zeroExtend 64
  zone0 s (index u tab raw (s.getReg .x27)) raw (rv64_remu q (s.getReg .x24))
def gates (s : MachineState) (v w z raw : Word) :=
  let q := rv64_divu v (s.getReg .x14) * s.getReg .x16 + rv64_divu z (s.getReg .x15)
  if !BitVec.ult v (s.getReg .x3) then false else
  if !BitVec.ult w (s.getReg .x4) then false else
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v raw

def limb (s : MachineState) (off : Word) := s.getMem (s.getReg .x12 + off)
def markQ (s : MachineState) (v z : Word) :=
  rv64_divu v (s.getReg .x14) * s.getReg .x16 + rv64_divu z (s.getReg .x15)
def A1 (s : MachineState) :=
  gates s (limb s 8 >>> (14 : Nat)) (limb s 16 >>> (2 : Nat))
    (limb s 24 >>> (1 : Nat)) (s.getMem (s.getReg .x12))
def A2 (s : MachineState) :=
  let v := s.getReg .x6
  let w := limb s 16 >>> (2 : Nat)
  let z := limb s 24 >>> (1 : Nat)
  let q := markQ s v z
  if !BitVec.ult w (s.getReg .x4) then false else
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A3 (s : MachineState) :=
  let v := s.getReg .x6
  let z := limb s 24 >>> (1 : Nat)
  let q := markQ s v z
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A4 (s : MachineState) :=
  let v := s.getReg .x6
  let q := markQ s v (s.getReg .x28)
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A5 (s : MachineState) :=
  positioned s (s.getReg .x7) (s.getReg .x6) (s.getMem (s.getReg .x12))
def A6 (s : MachineState) :=
  let raw := s.getMem (s.getReg .x12)
  zone0 s (index (s.getReg .x28) ((s.getWord32 (s.getReg .x6)).zeroExtend 64) raw (s.getReg .x27)) raw (s.getReg .x11)
def A7 (s : MachineState) :=
  let raw := s.getMem (s.getReg .x12)
  zone0 s (index (s.getReg .x28) (s.getReg .x6) raw (s.getReg .x27)) raw (s.getReg .x11)
def A8 (s : MachineState) := zone1 s (s.getReg .x28 - s.getReg .x29) (s.getReg .x7) (s.getReg .x11)
def A9 (s : MachineState) := zone2 s (s.getReg .x28 - s.getReg .x29) (s.getReg .x7) (s.getReg .x11)
def A10 (s : MachineState) := hit s (312 + rv64_divu (s.getReg .x28 - s.getReg .x29) 26496) (s.getReg .x7) (s.getReg .x11)
def A11 (s : MachineState) := hit s (312 + rv64_divu (s.getReg .x28) 787200) (s.getReg .x7) (s.getReg .x11)
def A12 (s : MachineState) := hit s (0 + rv64_divu (s.getReg .x28) 26240) (s.getReg .x7) (s.getReg .x11)
def A13 (s : MachineState) := hit s (0 + rv64_divu (s.getReg .x28) 715200) (s.getReg .x7) (s.getReg .x11)
def A14 (s : MachineState) := hit s (s.getReg .x12 + rv64_divu (s.getReg .x28) (s.getReg .x6)) (s.getReg .x7) (s.getReg .x11)
def A15 (s : MachineState) := if s.getReg .x11 != s.getReg .x23 then false else clearPair s (s.getReg .x12) (s.getReg .x7)
def A16 (s : MachineState) := clearPair s (s.getReg .x12) (s.getReg .x7)
def A17 (s : MachineState) := if s.getReg .x11 != s.getReg .x22 then false else clearPair s (s.getReg .x12) (s.getReg .x7)
def A18 (s : MachineState) := clearPair s (s.getReg .x12) (s.getReg .x7)
def A19 (s : MachineState) := if forbidden s 397312 (slot (s.getReg .x12) (s.getReg .x7)) == 0 then true else false
def A20 (_ : MachineState) := false

theorem transition {x y : Bool} {p c d : Word} {test : Bool}
    (hp : p = if test then c else d) (hn : c ≠ d) (h : Bool)
    (he : h = if test then x else y) : (p = c → h = x) ∧ (p = d → h = y) := by
  rw [hp,he]
  split <;> simp_all [Ne.symm hn]
-- Generated transitions
theorem flow1 (s : MachineState) :
    ((b1.res.toState s).pc = 4932#64 → A1 s = A20 (b1.res.toState s)) ∧
    ((b1.res.toState s).pc = 4596#64 → A1 s = A2 (b1.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4596#64) (test:=_) rfl (by decide) _ rfl
theorem flow2 (s : MachineState) :
    ((b2.res.toState s).pc = 4932#64 → A2 s = A20 (b2.res.toState s)) ∧
    ((b2.res.toState s).pc = 4608#64 → A2 s = A3 (b2.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4608#64) (test:=_) rfl (by decide) _ rfl
theorem flow3 (s : MachineState) :
    ((b3.res.toState s).pc = 4932#64 → A3 s = A20 (b3.res.toState s)) ∧
    ((b3.res.toState s).pc = 4620#64 → A3 s = A4 (b3.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4620#64) (test:=_) rfl (by decide) _ rfl
theorem flow4 (s : MachineState) :
    ((b4.res.toState s).pc = 4932#64 → A4 s = A20 (b4.res.toState s)) ∧
    ((b4.res.toState s).pc = 4640#64 → A4 s = A5 (b4.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4640#64) (test:=_) rfl (by decide) _ rfl
theorem flow5 (s : MachineState) : A5 s = A6 (b5.res.toState s) := rfl
theorem flow6 (s : MachineState) : A6 s = A7 (load6 s) := rfl
theorem flow7 (s : MachineState) :
    ((b7.res.toState s).pc = 4808#64 → A7 s = A13 (b7.res.toState s)) ∧
    ((b7.res.toState s).pc = 4724#64 → A7 s = A8 (b7.res.toState s)) := by
  exact transition (c:=4808#64) (d:=4724#64) (test:=_) rfl (by decide) _ rfl
theorem flow8 (s : MachineState) :
    ((b8.res.toState s).pc = 4792#64 → A8 s = A12 (b8.res.toState s)) ∧
    ((b8.res.toState s).pc = 4740#64 → A8 s = A9 (b8.res.toState s)) := by
  exact transition (c:=4792#64) (d:=4740#64) (test:=_) rfl (by decide) _ rfl
theorem flow9 (s : MachineState) :
    ((b9.res.toState s).pc = 4776#64 → A9 s = A11 (b9.res.toState s)) ∧
    ((b9.res.toState s).pc = 4756#64 → A9 s = A10 (b9.res.toState s)) := by
  exact transition (c:=4776#64) (d:=4756#64) (test:=_) rfl (by decide) _ rfl
theorem flow10 (s : MachineState) : A10 s = A14 (b10.res.toState s) := rfl
theorem flow11 (s : MachineState) : A11 s = A14 (b11.res.toState s) := rfl
theorem flow12 (s : MachineState) : A12 s = A14 (b12.res.toState s) := rfl
theorem flow13 (s : MachineState) : A13 s = A14 (b13.res.toState s) := rfl
theorem flow14 (s : MachineState) :
    ((b14.res.toState s).pc = 4848#64 → A14 s = A17 (b14.res.toState s)) ∧
    ((b14.res.toState s).pc = 4840#64 → A14 s = A15 (b14.res.toState s)) := by
  exact transition (c:=4848#64) (d:=4840#64) (test:=_) rfl (by decide) _ rfl
theorem flow15 (s : MachineState) :
    ((b15.res.toState s).pc = 4932#64 → A15 s = A20 (b15.res.toState s)) ∧
    ((b15.res.toState s).pc = 4844#64 → A15 s = A16 (b15.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4844#64) (test:=_) rfl (by decide) _ rfl
theorem flow16 (s : MachineState) : A16 s = A18 (b16.res.toState s) := rfl
theorem flow17 (s : MachineState) :
    ((b17.res.toState s).pc = 4932#64 → A17 s = A20 (b17.res.toState s)) ∧
    ((b17.res.toState s).pc = 4852#64 → A17 s = A18 (b17.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4852#64) (test:=_) rfl (by decide) _ rfl
theorem flow18 (s : MachineState) :
    ((b18.res.toState s).pc = 4932#64 → A18 s = A20 (b18.res.toState s)) ∧
    ((b18.res.toState s).pc = 4884#64 → A18 s = A19 (b18.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4884#64) (test:=_) rfl (by decide) _ rfl
theorem flow19 (s : MachineState) :
    ((b19.res.toState s).pc = 4948#64 → A19 s = true) ∧
    ((b19.res.toState s).pc = 4932#64 → A19 s = A20 (b19.res.toState s)) := by
  exact transition (c:=4948#64) (d:=4932#64) (test:=_) rfl (by decide) _ rfl
end Alias29.Images.Hot
-- probe orig032 1231
