import Uniform2754IncompleteD1ShortBill
import Uniform2754IncompleteD1ShortData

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

theorem pairSumEq (u q k n : ℕ) : shortSum u q k n = pairTotal u q k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shortSum,pairTotal,ih]
    have e : priceDate 1 = 1 := by decide
    rw [shortTerm,shortRate,rankAtKey]
    simp only [e,show (1:ℕ)/4 = 0 by decide,if_true,show (2:ℕ)^(1%4) = 2 by decide]
    rfl

theorem shortAnchor {u q : ℕ} (hq : q ≤ 28) (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (z : ℕ × ℕ) :
    anchorCost rankPrice (shortRow u q) z ≤ (shortBill u q z : ℚ) / 2^76 / q.factorial / 2^256 := by
  have hw : 0 < (shortRow u q).width := by change 0 < u; omega
  refine (root_bound (shortRow u q) hw _ (MassPass.nn rankPrice (shortRow u q) z 2)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have fp := firstPass (r:=shortRow u q) hq hu Nat.zero_lt_one
    (step rankPrice (shortRow u q) 1 (payout z))
    (step_nn _ _ _ _ (MassPass.nn rankPrice (shortRow u q) z 0))
  rw [←shortEvalEq hq]
  exact fp

def shortData (u : ℕ) := if u = 16 then shortData16 else if u = 32 then shortData32 else shortData64

def shortCap (u : ℕ) (z : ℕ × ℕ) :=
  if z.1 ≤ 28 ∧ z.2 = 1 then digit 272 z.1 (shortData u) else 0

theorem shortChecked {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (z : ℕ × ℕ) :
    anchorCost rankPrice (shortRow u 28) z ≤ (shortCap u z : ℚ) / 2^256 := by
  have ok : pairAudit u 28 (shortData u) 29 = true := by
    rcases hu with rfl|rfl|rfl
    · exact shortAudit16
    · exact shortAudit32
    · exact shortAudit64
  refine (shortAnchor le_rfl hu z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [shortBill,shortCap]
  split
  · rename_i h
    rw [←pairAuditEq ok _ (Nat.lt_succ_of_le h.1),pairCost,pairSumEq,div_div,
      ←Nat.cast_ofNat (R:=ℚ) (n:=2),←Nat.cast_pow,←Nat.cast_mul]
    exact ceilDiv_bound _ (by positivity)
  simp

#print axioms shortAnchor
#print axioms shortChecked
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
