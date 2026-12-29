import SignLogWrite2752
import SignLogCapPads2752
import SignSavedPath
import SignMenuRouteFrame

/-! See docs/reduction/SignLogCapFrame2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
variable {s t u w : MachineState} {p : Place}

theorem packed_pos (d : Stores.Decoded u p) : (u.getMem 4320).toNat = Keys.pos p := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  have := p.2.2.2.isLt
  rw [d.packed,Stores.packCoords]
  simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show p.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.2.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.2.2.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.1.val <<< 9 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show p.2.2.1.val <<< 19 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show p.2.2.2.val <<< 28 < 2^64 by rw [Nat.shiftLeft_eq]; omega)]
  unfold Keys.pos
  rw [← Keys.pos_or _ _ _ _ (by omega) (by omega) (by omega)]
  simp only [Nat.or_assoc,Nat.or_comm]

def RetryAddress (q : Word) : Prop :=
  RetryWord q ∨ (Refusal.Region q ∨ LogCap.PackWord q) ∨ q ∈ [16,24,0x18d0,0x18d8,0x1910,0x1918,0x1920,4320]

structure RetryFrame (v t : MachineState) : Prop where
  stack : t.getReg .x2 = 0x18d0
  mem : ∀ q, RetryAddress q → t.getMem q = v.getMem q

def pathSeed (q : Word) : Prop := SavedPath.region q ∨ (q = 16 ∨ q = 24) ∨ LogCap.PackWord q

def retryExtra (q : Word) : Prop :=
  pathSeed q ∨ ∃ i : ℕ, i ≤ 26 ∧ q = BitVec.ofNat 64 (0x58200 + 8*i)

theorem route_retry (stack : t.getReg .x2 = 0x18d0)
    (fr : Attached.Route.Frame retryExtra w t) :
    RetryFrame w t ∧ ∀ q, SavedPath.region q → t.getMem q = w.getMem q := by
  refine ⟨⟨stack,?_⟩,fun q hq => fr q (.inr (.inr (.inl (.inl (.inl hq)))))⟩
  intro q hq
  apply fr
  rcases hq with hq | ((row | pair | log) | pack) | regs
  · exact .inl hq
  · exact .inr (.inl (.inl row))
  · exact .inr (.inl (.inr pair))
  · exact .inr (.inr (.inl (.inr log)))
  · exact .inr (.inr (.inl (.inl (.inr (.inr pack)))))
  · simp only [List.mem_cons] at regs
    rcases regs with rfl|rfl|regs
    · exact .inr (.inr (.inl (.inl (.inr (.inl (.inl rfl))))))
    · exact .inr (.inr (.inl (.inl (.inr (.inl (.inr rfl))))))
    right; right; right
    simp only [List.not_mem_nil,or_false] at regs
    rcases regs with rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold Attached.Route.Counter Attached.Route.Fields <;> decide

#print axioms packed_pos
#print axioms route_retry
end Alias29.U2752.SignerLog.Scan
