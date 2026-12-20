import Uniform2754IncompletePrefixSideRates
import Uniform2754IncompletePrefixAreaTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

theorem areaSideTable (m q L h : ℕ) (A : Row t)
    (check : t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat)
    (v : Tilt q t h L)
    (terms : ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ x : ℚ, 0 < x ∧
        Layout.areaScale (L:=L) v A.roots r (A.tiltPrice L) x *
          Layout.unitTotal m q L (A.tiltPrice L)
            (Layout.areaBonus (L:=L) v A.roots r (A.tiltPrice L) x) ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r) :
    AreaTable A q L h (Layout.reduced m q L) := by
  refine ⟨check,v,fun r hr req => ?_⟩
  obtain ⟨zero,x,hx,lim⟩ := terms r hr req
  exact ⟨zero,x,hx,(Layout.areaSide (L:=L) m v A.roots r (A.tiltPrice L).property hx.le).trans lim⟩

#print axioms areaSideTable
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
