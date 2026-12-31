import Top2752ScanUseTurn
import Top2752ScanUseModel

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

/-- The registers the loop may change. -/
def loopRegs : List Reg := tipRegs ++ [.x29, .x31]

/-- The turns left from row `i`, column `j`. -/
def turns (Lu Ru : List Nat) (i j : Nat) : Nat := (Lu.length - i) * (Ru.length + 1) - j

/-- Steps per turn at most. -/
def turnB (P : Nat) : Nat := 28 * HT3.Frames.capacity P + 74

theorem turns_col {Lu Ru : List Nat} {i j : Nat} (hi : i < Lu.length) (hj : j ≤ Ru.length) :
    1 ≤ turns Lu Ru i j ∧ turns Lu Ru i (j + 1) + 1 = turns Lu Ru i j := by
  unfold turns
  have : Ru.length + 1 ≤ (Lu.length - i) * (Ru.length + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  generalize (Lu.length - i) * (Ru.length + 1) = M at *
  omega

theorem turns_row {Lu Ru : List Nat} {i : Nat} (hi : i + 1 < Lu.length) :
    turns Lu Ru (i + 1) 0 + 1 = turns Lu Ru i Ru.length := by
  unfold turns
  rw [show Lu.length - i = (Lu.length - (i + 1)) + 1 by omega, Nat.succ_mul]
  generalize (Lu.length - (i + 1)) * (Ru.length + 1) = M
  omega

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

theorem clob_loop : ∀ r ∈ clob, r ∈ loopRegs := by decide

theorem tip_loop : ∀ r ∈ tipRegs, r ∈ loopRegs := by decide

theorem away_puts (hP2 : P < 412) {s : MachineState} {k : Nat}
    (hk : k < HT3.Frames.capacity P) (v x : Nat) {p : Word} (hp : Away P p) :
    (TopBatch.put (TopBatch.put s (outAt P + 4 * k) v) (0x92000 + 64 * P + 52) x).getMem p =
      s.getMem p := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  obtain ⟨-, w1, w2⟩ := hp
  have vpos : TopBatch.Valid (outAt P + 4 * k) := ⟨by omega, by omega⟩
  have vu : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  rw [TopBatch.mem_other _ _ vu p (by omega), TopBatch.mem_other _ _ vpos p (by omega)]

end Alias29.U2752.Top.Mem
