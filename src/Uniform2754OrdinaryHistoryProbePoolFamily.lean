import Uniform2754OrdinaryHistoryProbePoolMixture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance familyProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Family (α : Type) where
  domain : Finset α
  weight : α → ℚ
  center : α → ℚ
  active : α → ℚ

variable {α : Type}
def Family.power (Z : Family α) (n k : ℕ) : ℚ :=
  ∑ a ∈ Z.domain,Z.weight a*(Z.center a^n*Z.active a^k)

def Prices (T : RimArithmetic.Rates) (Z : Rim.Span → Family α) :=
  ∀ U n k,n+k ≤ 78 → T (cut U) n k=(Z U).power n k

abbrev GuardDraw := PhysicalRanks.Column × Finset Probe
variable {J : Type} (target : PhysicalRanks.Column → Path) (rho : PhysicalRanks.Column → Ranks J)

def guardFamily (U : Rim.Span) : Family GuardDraw where
  domain := univ ×ˢ guardSet.powerset
  weight z := (-1:ℚ)^z.2.card / 1020
  center z := (base (target z.1) (rho z.1) z.2:ℚ)/1020
  active z := ((Rim.five (rho z.1) (target z.1) U z.2:ℚ)/1020)/256

theorem guardPrices (a : ∀ c,(target c).dir 44=c.1)
    (b : ∀ c,(target c).dir 45=c.2.1)
    (goal : ∀ c,(rho c).last=PhysicalRanks.word c.2.2.1)
    (hc : ∀ c d,(rho c).column d=PhysicalRanks.word d.2.2.1) :
    Prices (RimArithmetic.normalized 1020 RimArithmetic.guards) (guardFamily target rho) := by
  intro U n k size
  rw [←guardAverage target rho a b goal hc U n k size,Family.power,guardFamily]
  rw [sum_product,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro B _
  simp only [guardMoment]
  ring

#print axioms guardPrices
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
