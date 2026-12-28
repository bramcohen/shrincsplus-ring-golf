import OwnerMatchedScan2752

/-! Even on a twin, the scan only writes high marker halves at slots.
Outside the frame header all low words survive, including labels and links. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

theorem Outcome.low (out : Outcome s u n) (x : Word) :
    extractWord32 (u.getMem x) 0 = extractWord32 (s.getMem x) 0 := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,_,_,_,_,mem⟩
  · rw [mem]
  rw [mem]
  split_ifs with h k
  · rw [h];exact (flag_halves _).1
  · rw [k];exact (flag_halves _).1
  · rfl

end Alias29.U2752.TopTwins

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopTwins (Layout Miss)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {s t : MachineState} {base : Word} {i n : Nat}

theorem Scanned.low (out : Scanned base i s t n) (x : Word) :
    extractWord32 (t.getMem x) 0 = extractWord32 (s.getMem x) 0 := by
  by_cases eq : x = s.getReg .x4
  · rw [eq];exact out.start
  obtain ⟨u,scan,_,after⟩ := out.scan
  rw [after x eq]
  exact scan.low x

theorem Scanned.marked (out : Scanned base i s t n) (bad : s.getReg .x26 ≠ 0) :
    t.getReg .x26 ≠ 0 := by
  obtain ⟨u,scan,flag,_⟩ := out.scan
  rcases scan with ⟨_,same,_⟩ | ⟨i,_,_,_,one,_⟩
  · rw [flag,same];exact bad
  · rw [flag,one];decide

theorem Scanned.clean (out : Scanned base i s t n) (ok : t.getReg .x26 = 0) :
    s.getReg .x26 = 0 ∧ Miss s n ∧ ∀ p, p ≠ s.getReg .x4 → t.getMem p = s.getMem p := by
  obtain ⟨u,scan,flag,after⟩ := out.scan
  rcases scan with ⟨miss,same,mem⟩ | ⟨i,_,_,_,one,_⟩
  · exact ⟨(flag.trans same).symm.trans ok,miss,fun p h => (after p h).trans (mem p)⟩
  · rw [flag,one] at ok
    contradiction

theorem Scanned.outside (out : Scanned base i s t n) (h : Layout s n)
    (x : Word) (ne : x ≠ s.getReg .x4)
    (outside : x.toNat < (s.getReg .x16).toNat ∨
      (s.getReg .x8).toNat + 32 ≤ x.toNat) : t.getMem x = s.getMem x := by
  obtain ⟨u,scan,_,after⟩ := out.scan
  rw [after x ne]
  rcases scan with ⟨_,_,mem⟩ | ⟨j,hj,_,_,_,mem⟩
  · exact mem x
  have bounds := h.slot_bound hj
  have entries := h.entries
  have room := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have sep (w : Word) (lo : (s.getReg .x16).toNat ≤ w.toNat)
      (hi : w.toNat ≤ (s.getReg .x8).toNat) : x ≠ w + 24 := by
    intro eq
    have num : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at outside
    omega
  rw [mem,if_neg (sep _ (by omega) le_rfl),if_neg (sep _ (by omega) (by omega))]

#print axioms Scanned.low
#print axioms Scanned.clean
#print axioms Scanned.marked
#print axioms Scanned.outside
end Alias29.U2752.OwnerMatched
