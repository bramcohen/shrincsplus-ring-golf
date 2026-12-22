import Uniform2754CompleteRollNum
import Uniform2754CompleteTerminalGrid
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

/-- Integer checks on the finite support of each successor table. -/
structure GridSteps (n s Q R : ℕ) (W : ℕ → MenuGrid) (T : ℕ → Grid)
    (P : ℕ → Finset Rolling.Census) : Prop where
  qpos : 0 < Q
  rpos : 0 < R
  last : ∀ p : Rolling.Census, p.load ≤ n → terminalGrid Q p ≤ T 36 p
  listed : ∀ d, s ≤ d → d < 36 → d%4 = 0 → ∀ p : Rolling.Census,
    p.load ≤ n → T (d+4) p ≠ 0 → p ∈ P d
  bounded : ∀ d, s ≤ d → d < 36 → d%4 = 0 → ∀ p ∈ P d, p.load ≤ n
  paid : ∀ d, s ≤ d → d < 36 → d%4 = 0 → ∀ z : Rolling.Census, z.load ≤ n →
    rollNum n d (W d) (T (d+4)) (P d) z ≤ T d z * R * laneDen n (decide (d=32))

theorem GridSteps.steps {Q R : ℕ} {W : ℕ → MenuGrid} {T : ℕ → Grid}
    {P : ℕ → Finset Rolling.Census} (h : GridSteps n s Q R W T P) :
    Steps n s (fun d => (binTable n (rationalMenu R (W d))).step d)
      (fun d => rationalGrid Q (T d)) := by
  have qpos : (0:ℚ) < Q := by exact_mod_cast h.qpos
  have rpos : (0:ℚ) < R := by exact_mod_cast h.rpos
  constructor
  · intro p hp
    exact (terminalGrid_cap Q h.qpos p).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.last p hp)) qpos.le)
  intro d lo hi four z hz
  have bounded := h.bounded d lo hi four
  refine (sparseRoll_cap n d _ _ (P d) z ?_ ?_ bounded).trans ?_
  · intro p
    unfold rationalGrid
    positivity
  · intro p l ne
    refine h.listed d lo hi four p (l.trans hz) ?_
    intro eq
    simp [rationalGrid,eq] at ne
  have pos : (0:ℚ) < laneDen n (decide (d=32)) := by exact_mod_cast laneDen_pos n _
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos qpos rpos) pos)
  rw [← rollNum_eq _ _ _ _ _ _ _ _ h.qpos h.rpos bounded]
  refine (Nat.cast_le.mpr (h.paid d lo hi four z hz)).trans_eq ?_
  simp only [rationalGrid,Nat.cast_mul]
  field_simp

#print axioms GridSteps.steps

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
