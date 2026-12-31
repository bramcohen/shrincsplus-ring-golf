import InputLayout2752
import OutputStores2752

/-! Words for a terminal public-key comparison. The supplied key is
read from the 2,752 verifier layout. A caller need only preserve the
two words at 32 and 40 while deriving the computed key elsewhere. -/

namespace Alias29.U2752.KeyExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def lo (pk : PublicKey) := pk.extractLsb' 0 64
def hi (pk : PublicKey) := pk.extractLsb' 64 64

structure Stored (s : MachineState) (pk : PublicKey) : Prop where
  low : s.getMem 32 = lo pk
  high : s.getMem 40 = hi pk

structure Packed (s : MachineState) (computed : PublicKey) : Prop where
  first : accessValid (s.getReg .x12) 8 = true
  second : accessValid (s.getReg .x12 + 8) 8 = true
  low : s.getMem (s.getReg .x12) = lo computed
  high : s.getMem (s.getReg .x12 + 8) = hi computed

variable {s t : MachineState} {pk : PublicKey} {kg sg vf : Image}

theorem Stored.of_buffer (buf : readBuffer s 32 16 = pk) : Stored s pk := by
  have h := (Pack.read_iff s 32 2 pk (by decide) (by decide)).mp buf
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

theorem Stored.of_inputs {input : Input size .verify} (e : readInputs .verify s = input) :
    Stored s input.2.1 := by
  have h := congrArg (fun i : Input size .verify => i.2.1) e
  change readBuffer s 32 16 = input.2.1 at h
  exact of_buffer h

theorem Stored.initial (input : Input size .verify) (fits : vf.byteSize < MAX_PROGRAM_BYTES) :
    Stored (initialState (submission kg sg vf) .verify input) input.2.1 := by
  have e := (loaded (kg := kg) (sg := sg) (vf := vf) .verify input fits).inputs
  exact of_inputs e

theorem Stored.keep (h : Stored s pk)
    (low : t.getMem 32 = s.getMem 32) (high : t.getMem 40 = s.getMem 40) :
    Stored t pk := ⟨low.trans h.low, high.trans h.high⟩

/-- The two output words and pointer in the public packing interface
of Alias29PkPack suffice. This does not assume a particular packer. -/
theorem Packed.of_output (ptr : s.getReg .x12 = 0x1040)
    (low : s.getMem 0x1040 = lo pk) (high : s.getMem 0x1048 = hi pk) : Packed s pk := by
  constructor <;> rw [ptr]
  · decide
  · decide
  · exact low
  · exact high

def diff (a b x y : Word) := (a ^^^ x) ||| (b ^^^ y)

theorem diff_zero (computed supplied : PublicKey) :
    diff (lo computed) (hi computed) (lo supplied) (hi supplied) = 0#64 ↔
      computed = supplied := by
  have join (v : PublicKey) : hi v ++ lo v = v := by
    rw [hi, lo, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
    exact BitVec.extractLsb'_eq_self
  rw [diff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨l, h⟩
    exact (join computed).symm.trans (by rw [l, h, join])
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem status (computed supplied : PublicKey) :
    (if (0 : Word).ult (diff (lo computed) (hi computed) (lo supplied) (hi supplied))
     then (1 : Word) else 0) = if computed = supplied then 0 else 1 := by
  simp only [← diff_zero]
  generalize diff _ _ _ _ = d
  rw [BitVec.ult_eq_decide, show (0 : Word).toNat = 0 from rfl]
  by_cases h : d = 0#64
  · rw [if_neg (by simp [h]), if_pos h]
  · have nz : d.toNat ≠ 0 := fun e => h (BitVec.toNat_inj.mp e)
    rw [if_pos (decide_eq_true (Nat.pos_of_ne_zero nz)), if_neg h]

#print axioms Stored.of_buffer
#print axioms Stored.of_inputs
#print axioms Stored.initial
#print axioms Stored.keep
#print axioms Packed.of_output
#print axioms diff_zero
#print axioms status
end Alias29.U2752.KeyExit

-- rss41002
