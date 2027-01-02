import SignLogCapMomentTrace2752

/-! FirstCutSetup2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Uniform2752.Asked (calls)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
variable {D : Finset Query}

namespace Cuts
variable {M : Type} (r : ℕ → ℕ → M → Prop) (u : ℕ → Prop) (s : ℕ → M) (L : ℕ)
    (b : ℕ → ℕ)

theorem first_level : status r u s L 0 = none ∨ status r u s L 0 = some 0 := by
  by_cases h : ∃ n, n < L ∧ u n ∧ r 0 0 (s n)
  · right
    have e : cutAt r u s L 0 = some (Nat.find h,0) := by rw [cutAt,dif_pos h]
    simp [status,e]
  · left
    have e : cutAt r u s L 0 = none := by rw [cutAt,dif_neg h]
    simp [status,e]

theorem first_charge_le_end (mono : Monotone b) : cut r u s L b 0 ≤ b L := by
  unfold cut
  cases e : status r u s L 0 with
  | none => simp
  | some j =>
    rw [if_neg (by simp)]
    exact mono (cut_ready e).1.le

theorem first_charge_le_ready (mono : Monotone b) {k : ℕ}
    (hk : k < L) (hu : u k) (hr : r 0 0 (s k)) : cut r u s L b 0 ≤ b k := by
  have h : ∃ n, n < L ∧ u n ∧ r 0 0 (s n) := ⟨k,hk,hu,hr⟩
  have e : cutAt r u s L 0 = some (Nat.find h,0) := by rw [cutAt,dif_pos h]
  have st : status r u s L 0 = some 0 := by simp [status,e]
  have ht : time r u s L 0 = Nat.find h := by simp [time,e]
  unfold cut
  rw [st,if_neg (by simp),ht]
  exact mono (Nat.find_min' h ⟨hk,hu,hr⟩)

#print axioms first_level
#print axioms first_charge_le_end
#print axioms first_charge_le_ready
end Cuts

end
end Alias29.U2752.LogCap.Price
