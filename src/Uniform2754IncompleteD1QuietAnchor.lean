import Uniform2754IncompleteD1QuietBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem quietAnchor {r : Row} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (last : r.last ≤ 3) {d : ℕ} (hd : r.last = d+1) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤
      (quietBill r.width r.lanes d z : ℚ) / 2^quietExponent d / r.lanes.factorial / 2^256 := by
  have hw : 0 < r.width := by omega
  refine (root_bound r hw _ (MassPass.nn rankPrice r z (r.last+1))).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [unrestricted,Nat.sub_self,hd,←quietEvalEq (r:=r) (by omega) (by omega) last hd hq]
  exact firstPass hq hu (by omega) _ (MassPass.nn rankPrice r z (d+1))

theorem quietChecked {u d data : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (hd : d ≤ 2) (ok : quietAudit u 28 d data 29 = true) (z : ℕ × ℕ) :
    anchorCost rankPrice ⟨u,28,d+1⟩ z ≤
      ((if z.1 ≤ 28 ∧ z.2 = 1 then digit 272 z.1 data else 0 : ℕ) : ℚ) / 2^256 := by
  refine (quietAnchor (r:=⟨u,28,d+1⟩) le_rfl hu (by dsimp; omega) rfl z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [quietBill]
  split
  · rename_i h
    rw [←quietAuditEq ok _ (Nat.lt_succ_of_le h.1),quietCost,div_div,
      ←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
    exact ceilDiv_bound _ (by positivity)
  simp

#print axioms quietChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
