import Uniform2754CompleteCurve
import Alias29EndFull
import Alias29PinAllWays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

open _root_.Alias29.FastEnd

/-- Existing signed rank and guard invoice, with the terminal clipping
implemented by conversion to a natural numerator. -/
def endDen (k h : ℕ) : ℕ := 32400^(2*(k+h)) * 2025 * 2025 * 1020^5 * h.factorial

theorem endDen_pos (k h : ℕ) : 0 < endDen k h := by
  unfold endDen
  positivity

theorem terminalBook (k h : ℕ) :
    endTable (Rolling.terminal k h) = ((result8 k h).toNat : ℚ) / endDen k h := by
  have f : (endDen k h : ℚ) = fullDen8 k h * h.factorial := by
    simp only [endDen,fullDen8,priceDen4,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have u : (result8 k h : ℚ) = fullDen8 k h * table8 k h := by
    rw [resultEq8,fullEq8 book8 bookOk]
  have p : 0 < fullDen8 k h := by unfold fullDen8 priceDen4;positivity
  have e : ((result8 k h).toNat : ℚ) = max (result8 k h : ℚ) 0 := by
    by_cases a : 0 ≤ result8 k h
    · rw [max_eq_left (by exact_mod_cast a),←Int.cast_natCast,Int.toNat_of_nonneg a]
    have b := le_of_not_ge a
    rw [max_eq_right (by exact_mod_cast b),Int.toNat_of_nonpos b,Nat.cast_zero]
  have base : endTable (Rolling.terminal k h) = endTariff k h / h.factorial := by
    unfold endTable
    simp [Rolling.terminal]
  rw [base,e,f,u,←div_div,endTariff]
  by_cases a : 0 ≤ table8 k h
  · rw [max_eq_left a,max_eq_left (mul_nonneg p.le a),mul_div_cancel_left₀ _ p.ne']
  have b := le_of_not_ge a
  rw [max_eq_right b,max_eq_right (mul_nonpos_of_nonneg_of_nonpos p.le b),zero_div,zero_div,zero_div]

/-- A directed integer check for only the terminal censuses. -/
theorem lastCap (n Q : ℕ) (pos : 0 < Q) (Z : Rolling.Census → ℕ)
    (ok : ∀ k h, k+h ≤ n →
      (result8 k h).toNat * Q ≤ Z (Rolling.terminal k h) * endDen k h)
    (p : Rolling.Census) (hp : p.load ≤ n) : endTable p ≤ (Z p : ℚ) / Q := by
  by_cases e : p = Rolling.terminal p.centers p.b
  · have l : p.centers+p.b ≤ n := by unfold Rolling.Census.load at hp;omega
    rw [e,terminalBook,div_le_div_iff₀ (by exact_mod_cast endDen_pos _ _) (by positivity)]
    exact_mod_cast ok p.centers p.b l
  rw [endTable,if_neg e]
  positivity

#print axioms lastCap
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
