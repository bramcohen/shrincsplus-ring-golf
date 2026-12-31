import Alias29StartBase
import KeygenImage2752
import SignImage2752
import WordMem

/-! Shared HT3 batch-mode instructions in key generation and signing.
All addresses in the interface are byte offsets. Each output pointer
and each twin flag is a 32-bit word, potentially sharing a doubleword. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000

/-- From the `full` branch through the last jump of `filtered`. -/
def code : List (BitVec 32) :=
  [0x00039863, 0x000e0213, 0x00100393, 0xd79ff06f, 0x00426403, 0x02822623,
   0x01026403, 0x02041663, 0x00026403, 0x00426483, 0x03026683, 0x00947a63,
   0x0086a023, 0x02040413, 0x00468693, 0xff1ff06f, 0x02d22a23, 0x0880006f,
   0x00200393, 0x01026e03, 0x030e6e83, 0x034e6f03, 0x07eefa63, 0x070e6f83,
   0x074e6403, 0x068ff063, 0x000ee883, 0x000fe903, 0x004f8f93, 0x0188e403,
   0x01896483, 0xfe9412e3, 0x08620863, 0x00026403, 0x02c26483, 0xe89472e3,
   0x01046683, 0x01169663, 0x01446683, 0x01268663, 0x02040413, 0xfe9ff06f,
   0x03426483, 0x0084a023, 0x00448493, 0x02922a23, 0x03826403, 0xfa84e2e3,
   0x00c0006f, 0x004e8e93, 0xf91ff06f, 0x06620263, 0x03026403, 0x03426483,
   0x00040693, 0x02947063, 0x00046703, 0x00440413, 0x01c76783, 0xfe0798e3,
   0x00e6a023, 0x00468693, 0xfe5ff06f, 0x02d22a23, 0xfc020213, 0xf46202e3,
   0x00100393, 0xc79ff06f]

theorem keygen_at : CodeAt Keygen.Image2752.image 0x15f8 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 18500 in
set_option maxHeartbeats 1800000 in
theorem signer_at : CodeAt Signer.image 0x5cb8 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev w (n : Nat) := BitVec.ofNat 64 n

def Valid (n : Nat) : Prop := n % 4 = 0 ∧ n+4 ≤ 2^24

def read (s : MachineState) (n : Nat) := (s.getWord32 (w n)).toNat
def put (s : MachineState) (n v : Nat) := s.setWord32 (w n) (BitVec.ofNat 32 v)

variable {s t u : MachineState} {b k n v : Nat}

theorem small (h : n ≤ 2^24) : (w n).toNat = n :=
  bv_ofNat_toNat_of_lt (by omega)

theorem Valid.ok (h : Valid n) : accessValid (w n) 4 = true := by
  unfold Valid at h
  simp only [accessValid, rangeValid, MEMORY_BYTES, small (by omega : n ≤ 2^24)]
  simp [h.1]
  omega

theorem read_same (s : MachineState) (n : Nat) (hv : v < 2^32) :
    read (put s n v) n = v := by
  rw [read, put, getWord32_setWord32_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem read_other (s : MachineState) (v : Nat) (hn : Valid n) (hk : Valid k) (ne : n ≠ k) :
    read (put s n v) k = read s k := by
  unfold Valid at hn hk
  have an := small (by omega : n ≤ 2^24)
  have ak := small (by omega : k ≤ 2^24)
  have diff : w n ≠ w k := by intro h; rw [h, ak] at an; omega
  rw [read, put, getWord32_setWord32_ne _ _ _ _ (by rw [an]; exact hn.1)
    (by rw [ak]; exact hk.1) diff]
  rfl

theorem mem_other (s : MachineState) (v : Nat) (hn : Valid n) (z : Word)
    (hz : z.toNat + 8 ≤ n ∨ n + 4 ≤ z.toNat) :
    (put s n v).getMem z = s.getMem z := by
  unfold Valid at hn
  apply MachineState.getMem_setMem_ne
  intro eq
  rw [eq, alignToDword_toNat, small (by omega : n ≤ 2^24)] at hz
  omega

theorem ld (s : MachineState) (rd rs : Reg) (off : BitVec 12)
    (ptr : s.getReg rs = w b) (delta : signExtend12 off = w k) (h : Valid (b+k)) :
    ordinaryStep s (.base (.LWU rd rs off)) =
      some ((s.setReg rd (w (read s (b+k)))).setPC (s.pc + 4)) := by
  rw [classify_sound (m := .load .wu rd rs (signExtend12 off)) rfl, Micro.exec,
    ptr, delta, bv_ofNat_add, LoadKind.width, if_pos h.ok, LoadKind.read]
  have ext (x : BitVec 32) : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [w]
  exact congrArg (fun v => some ((s.setReg rd v).setPC (s.pc+4))) (ext _)

theorem sw (s : MachineState) (base rs : Reg) (off : BitVec 12)
    (ptr : s.getReg base = w b) (delta : signExtend12 off = w k) (h : Valid (b+k))
    (val : s.getReg rs = w v) :
    ordinaryStep s (.base (.SW base rs off)) =
      some ((put s (b+k) v).setPC (s.pc + 4)) := by
  rw [classify_sound (m := .store .w base rs (signExtend12 off)) rfl, Micro.exec,
    ptr, delta, val, bv_ofNat_add, StoreKind.width, if_pos h.ok, StoreKind.write]
  have trunc : (w v).truncate 32 = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    simp [w]
  rw [trunc]
  rfl

abbrev atPC (p : Word) (i : Nat) := p + w (4*i)

variable {im : Image} {p : Word}

theorem op (hc : CodeAt im p code) (i : Nat) {inst : Instr}
    (pc : s.pc = atPC p i) (step : ordinaryStep s (.base inst) = some t)
    (dec : code[i]?.bind decodeInstruction = some (.base inst))
    (cost : instructionCycles (.base inst) = 1) :
    Steps im s 1 1 t := by
  cases e : code[i]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have hf : fetch im s = some (.base inst) := (CodeAt.fetch_at hc _ _ e s pc).trans dec
    exact (Steps.step hf step (.refl _)).of_eq rfl cost

theorem plusPC (p : Word) (i : Nat) : atPC p i + 4 = atPC p (i+1) := by
  unfold atPC w
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  rfl

end Alias29.U2752.TopBatch

-- rss41002
