import SignLogCapLowerSaved2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopTwins (Layout Outcome slot)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s u t : MachineState} {n i : Nat} {b x : Word}

theorem scan_outside (h : Layout s n) (out : Outcome s u n)
    (gap : x.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ x.toNat) :
    u.getMem x = s.getMem x := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,hi,_,_,_,mem⟩
  · exact mem _
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have old := h.slot_bound hi
  have d : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (lower : (s.getReg .x16).toNat ≤ p.toNat)
      (up : p.toNat ≤ (s.getReg .x8).toNat) : x ≠ p + 24 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [BitVec.toNat_add_of_lt (by omega)] at he'
    omega
  rw [mem, if_neg (sep _ (by omega) le_rfl), if_neg (sep _ (by omega) (by omega))]

theorem save_outside (h : Layout s n) (a : Scanned b i s t n)
    (apart : x ≠ s.getReg .x4)
    (gap : x.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  obtain ⟨u,found,_,after⟩ := a.scan
  exact (after x apart).trans (scan_outside h found gap)

theorem save_flag (a : Scanned b i s t n) :
    t.getReg .x26 = s.getReg .x26 ∨ t.getReg .x26 = 1 := by
  obtain ⟨u,found,flag,_⟩ := a.scan
  rcases found with ⟨_,same,_⟩ | ⟨_,_,_,_,set,_⟩
  · exact .inl (flag.trans same)
  · exact .inr (flag.trans set)

#print axioms scan_outside
#print axioms save_outside
#print axioms save_flag
end Alias29.U2752.OwnerMatched.Meter
