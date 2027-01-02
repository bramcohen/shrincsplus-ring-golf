import Alias29StartBase
import SignImage2752
import WordMem

/-! The three owner-tree images use identical instructions to enter
the signer menu and scan the older tip records after its return. -/

namespace Alias29.U2752.Signer.OwnerTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

def code : List (BitVec 32) :=
  [0x00426403, 0x00026483, 0x409406b3, 0x02826703, 0x000077b7, 0xda878793,
   0x000780e7, 0x0ff7f913, 0x01242c23, 0x00042e23, 0x02848663, 0x0004b903,
   0x00f91e63, 0x0084b903, 0x01091a63, 0x00100d13, 0x01a4ae23, 0x01a42e23,
   0x00c0006f, 0x02048493, 0xfd9ff06f, 0x02040413, 0x00822223, 0xee0384e3,
   0xe9dff06f]

section
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

theorem height4 : CodeAt image 0x789c code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem height5 : CodeAt image 0x8080 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem height6 : CodeAt image 0x88e4 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

end

abbrev w (a : Nat) := BitVec.ofNat 64 a
abbrev atPC (p : Word) (i : Nat) := p + w (4*i)

def Valid (a : Nat) := a % 4 = 0 ∧ a + 4 ≤ 2^24
def read (s : MachineState) (a : Nat) := (s.getWord32 (w a)).toNat
def store (s : MachineState) (a v : Nat) := s.setWord32 (w a) (BitVec.ofNat 32 v)

variable {im : Image} {s t : MachineState} {p : Word} {a b k f n : Nat}

theorem Valid.ok (h : Valid a) : accessValid (w a) 4 = true := by
  unfold Valid at h
  simp only [accessValid, rangeValid, MEMORY_BYTES, bv_ofNat_toNat_of_lt (n := a) (by omega)]
  simp [h.1]
  omega

theorem plus (p : Word) (i : Nat) : atPC p i + 4 = atPC p (i+1) := by
  unfold atPC w
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  rfl

theorem single (hc : CodeAt im p code) (i : Nat) {inst : Instr}
    (pc : s.pc = atPC p i) (step : ordinaryStep s (.base inst) = some t)
    (dec : code[i]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 t := by
  cases e : code[i]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have op := (CodeAt.fetch_at hc i x e s pc).trans dec
    exact (Steps.step op step (.refl _)).of_eq rfl cost

theorem nextPC (hc : CodeAt im p code) (i : Nat) {inst : Instr}
    (pc : s.pc = atPC p i) (step : ordinaryStep s (.base inst) = some (t.setPC (s.pc+4)))
    (dec : code[i]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 (t.setPC (atPC p (i+1))) := by
  rw [← plus, ← pc]
  exact single hc i pc step dec cost

theorem save (s : MachineState) (base rs : Reg) (off : BitVec 12)
    (ptr : s.getReg base = w b) (delta : signExtend12 off = w k) (h : Valid (b+k)) :
    ordinaryStep s (.base (.SW base rs off)) =
      some ((store s (b+k) (s.getReg rs).toNat).setPC (s.pc+4)) := by
  rw [classify_sound (m := .store .w base rs (signExtend12 off)) rfl, Micro.exec,
    ptr, delta, bv_ofNat_add, StoreKind.width, if_pos h.ok, StoreKind.write]
  have tr : (s.getReg rs).truncate 32 = BitVec.ofNat 32 (s.getReg rs).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [tr]
  rfl

private theorem lwu (s : MachineState) (rd : Reg) (off : BitVec 12)
    (ptr : s.getReg .x4 = w f) (delta : signExtend12 off = w k) (h : Valid (f+k)) :
    ordinaryStep s (.base (.LWU rd .x4 off)) =
      some ((s.setReg rd (w (read s (f+k)))).setPC (s.pc+4)) := by
  rw [classify_sound (m := .load .wu rd .x4 (signExtend12 off)) rfl, Micro.exec,
    ptr, delta, bv_ofNat_add, LoadKind.width, if_pos h.ok, LoadKind.read]
  have ext (x : BitVec 32) : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [w]
  exact congrArg (fun v => some ((s.setReg rd v).setPC (s.pc+4))) (ext _)

/-- The caller exposes START, END and the owner field at offset 40. -/
structure Ready (s : MachineState) (f a n : Nat) : Prop where
  ptr : s.getReg .x4 = w f
  align : f % 8 = 0
  first : read s f = a
  last : read s (f+4) = a+32*n
  records : a%8 = 0
  apart : f+64 ≤ a
  room : a+32*n+32 ≤ 2^24

structure Calling (s t : MachineState) (p : Word) (f a n : Nat) : Prop where
  pc : t.pc = 0x6da8
  link : t.getReg .x1 = p+28
  dst : t.getReg .x8 = w (a+32*n)
  start : t.getReg .x9 = w a
  offset : t.getReg .x13 = w (32*n)
  owner : t.getReg .x14 = w (read s (f+40))
  keep : RegsPreserved [.x1,.x8,.x9,.x13,.x14,.x15] s t
  mem : t.mem = s.mem

/-- The seven instructions through JALR x1, x15. -/
theorem prepare (hc : CodeAt im p code) (pc : s.pc = p) (r : Ready s f a n) :
    ∃ t, Steps im s 7 7 t ∧ Calling s t p f a n := by
  have al := r.align
  have sep := r.apart
  have hi := r.room
  have end' := nextPC hc 0 (s := s) (by simpa [atPC,w] using pc)
    (lwu s .x8 4 (k := 4) r.ptr rfl ⟨by omega,by omega⟩) rfl rfl
  let u := (s.setReg .x8 (w (read s (f+4)))).setPC (atPC p 1)
  have start := nextPC hc 1 (s := u) rfl
    (lwu u .x9 0 (f := f) (k := 0) r.ptr rfl ⟨by omega,by omega⟩) rfl rfl
  let v := (u.setReg .x9 (w (read s f))).setPC (atPC p 2)
  have diff := nextPC hc 2 (s := v) (inst := .SUB .x13 .x8 .x9)
    (t := v.setReg .x13 (v.getReg .x8 - v.getReg .x9)) rfl rfl rfl rfl
  let x := (v.setReg .x13 (v.getReg .x8 - v.getReg .x9)).setPC (atPC p 3)
  have owner := nextPC hc 3 (s := x) rfl
    (lwu x .x14 40 (f := f) (k := 40) r.ptr rfl ⟨by omega,by omega⟩) rfl rfl
  let y := (x.setReg .x14 (w (read s (f+40)))).setPC (atPC p 4)
  have load := nextPC hc 4 (s := y) (inst := .LUI .x15 7)
    (t := y.setReg .x15 0x7000) rfl rfl rfl rfl
  let z := (y.setReg .x15 0x7000).setPC (atPC p 5)
  have addr := nextPC hc 5 (s := z) (inst := .ADDI .x15 .x15 (-600))
    (t := z.setReg .x15 0x6da8) rfl (by
      rw [classify_sound (m := .alu .x15 .add (.reg .x15) (.imm (-600))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval, show z.getReg .x15 = 0x7000 from rfl]
      rfl) rfl rfl
  let b := (z.setReg .x15 0x6da8).setPC (atPC p 6)
  have call : Steps im b 1 1 ((b.setReg .x1 (p+28)).setPC 0x6da8) := by
    refine single hc 6 (inst := .JALR .x1 .x15 0) rfl ?_ rfl rfl
    rw [classify_sound (m := .jalr .x1 .x15 0) rfl, Micro.exec,
      show b.pc = atPC p 6 from rfl, plus, show b.getReg .x15 = 0x6da8 from rfl,
      show ((0x6da8 : Word) + 0 &&& ~~~1#64) = 0x6da8 by decide]
    rfl
  refine ⟨_, (((((end'.trans start).trans diff).trans owner).trans load).trans addr).trans call,
    rfl, rfl, congrArg w r.last, congrArg w r.first, ?_, rfl, ?_, rfl⟩
  · change w (read s (f+4)) - w (read s f) = _
    rw [r.last, r.first, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel_left]
  · intro reg keep
    cases reg <;> first | exact absurd (by decide) keep | rfl

#print axioms prepare

end Alias29.U2752.Signer.OwnerTip
