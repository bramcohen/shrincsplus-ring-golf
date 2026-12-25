import PairWriteTier

/-! A full last-tier HT3 bank. Endpoint 13 has its high bit set,
its low limbs are nonzero, and every destination word starts nonzero.
Padding slot 6 must preserve that endpoint for slot 7. -/

namespace Alias29.U2752.PairWrite.Example
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

def image : Image := ⟨program 3 8, []⟩

def entry : MachineState where
  pc := 0x1000
  regs
    | .x14 => 59
    | .x24 => 0xffffffffffffffff
    | _ => 0
  mem w :=
    if 0x1610 ≤ w.toNat ∧ w.toNat < 0x1740 then
      BitVec.ofNat 64 ((w.toNat - 0x1610) / 8 + 1)
    else 0xabab

def ends (i : Nat) : Node := BitVec.ofNat 129 (2*i+1 + (2*i+2)*2^64 + 2^128)

theorem ready : Bank entry 59 ends (need 3 8) := by
  constructor
  · rfl
  all_goals
    intro i hi
    change i < 19 at hi
    interval_cases i <;> decide +kernel

/-- The high mask, two zero stores, next and last pair, and untouched
mutable header word all follow from the same 153-cycle execution. -/
theorem test :
    ∃ t, Steps image entry 153 153 t ∧
      t.getMem (dst 6 0) = 0x20000000000#64 ∧
      t.getMem (dst 6 56) = 0 ∧ t.getMem (dst 6 64) = 0 ∧
      t.getMem (dst 7 0) = 0x60000000000#64 ∧
      t.getMem (dst 7 40) = 27 ∧ t.getMem (dst 7 48) = 28 ∧
      t.getMem (dst 9 64) = 38 ∧ t.getMem (dst 7 8) = 0xabab := by
  have hc : CodeAt image entry.pc (program 3 8) := CodeAt.self _ (by decide +kernel)
  obtain ⟨t, run, pref, fr, _⟩ := build hc ready
  obtain ⟨pad, next⟩ := odd_boundary pref (by decide)
  have pair := next (by decide)
  have last := pref 9 (by decide)
  refine ⟨t, run, pad 0 (by decide), pad 56 (by decide), pad 64 (by decide), pair 0 (by decide),
    pair 40 (by decide), pair 48 (by decide), last 64 (by decide), ?_⟩
  rw [fr.mem]
  · rfl
  · intro p _ hp off hd
    change p < 10 at hp
    simp [fixed] at hd
    rw [Ne, ← BitVec.toNat_inj, dst, dst, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    omega

#print axioms ready
#print axioms test
end Alias29.U2752.PairWrite.Example
