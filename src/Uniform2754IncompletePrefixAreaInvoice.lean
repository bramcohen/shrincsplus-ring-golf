import Uniform2754IncompletePrefixScalarArea
import Uniform2754IncompletePrefixDirect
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
variable {h : ℕ} {A : Row (j.val+1)}

def AreaInvoice (A : Row (j.val+1)) (k : Fin 3) (q L h : ℕ) :=
  (j.val+1+11+h < 46 → ResidualCheck q (j.val+1+11) h ((L:ℤ)*size h).toNat) ∧
    ∃ v : Tilt q (j.val+1) h L, ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ (x : ℚ) (b : Layout.Outline → ℚ), 0 < x ∧
        (∀ d : ↥(Layout.catalog j k L q), Layout.areaCost d v A.roots r (A.tiltPrice L) x ≤
          b (Layout.outline (Layout.plan d))) ∧
        ∑ o ∈ Layout.outlines j k L q, b o ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r

theorem AreaInvoice.checks (hn : 0 < q) (early : j.val < 34)
    (stored : Layout.Stored j k hn A.moment) (inv : AreaInvoice (j:=j) A k q L h) :
    AreaChecks (j:=j) A k q L h := by
  obtain ⟨check,v,terms⟩ := inv
  refine ⟨check,v,fun r hr req => ?_⟩
  obtain ⟨zero,x,b,hx,cap,lim⟩ := terms r hr req
  refine ⟨zero,(groupArea j k L q v A.roots r).trans ?_⟩
  refine (Layout.scalarArea hn early _ _ (A.tiltPos L) stored v A.roots r hx b cap).trans ?_
  rw [div_le_iff₀ (pow_pos hx r),areaLimit,NNRat.cast_mul]
  refine (mul_le_mul_of_nonneg_left lim (by positivity)).trans (le_of_eq ?_)
  ring

#print axioms AreaInvoice.checks
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
